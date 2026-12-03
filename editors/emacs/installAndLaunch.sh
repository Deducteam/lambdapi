#!/bin/bash
#
# Usage: ./install.sh [EGLOT_V] [MATH_SYMB_V] [HIGHLIGHT_V]
#
set -euo pipefail

EGLOT_V="${1:-0}" # "0" to use the latest version. Default
MATH_SYMB_V="${2:-0}" # "0" to use the latest version. Default
HIGHLIGHT_V="${3:-0}" # "0" to use the latest version. Default

EMACS=/snap/bin/emacs
if [[ ! -x "$EMACS" ]]; then
    echo "Install Emacs ..."
    sudo snap install emacs --classic
fi

ROOT="${ROOT:-$HOME}"
ELPA="$ROOT/.emacs.d/elpa"

die() { echo "error: $*" >&2; exit 1; }

emacs_batch() { HOME="$ROOT" "$EMACS" --batch "$@"; }

# ---- git helpers ----

clone() {
    local url=$1
    local name; name=$(basename "$url" .git)
    local dir="$ELPA/$name"
    if [[ -d "$dir/.git" ]]; then
        echo "$name already cloned."
    else
        git clone --quiet "$url" "$dir"
        echo "$name cloned to $dir."
    fi
    # In case the repo has been cloned but not all commits are there (for picking a particular version)
    if [[ "$(git -C "$dir" rev-parse --is-shallow-repository)" == true ]]; then
        git -C "$dir" fetch --quiet --unshallow --tags origin
    # Otherwise, just fetch the tags
    else
        git -C "$dir" fetch --quiet --tags origin
    fi
}

commit_of() {
    local name=$1
    local version=$2
    local dir="$ELPA/$name"
    if [[ "$version" == 0 ]]; then
        # if version = 0, use the last commit in the master/main branch
        git -C "$dir" rev-parse --verify --quiet "origin/HEAD^{commit}"
    elif [[ "$version" =~ ^[0-9]{8}\.[0-9]{4}$ ]]; then
        # if version is a date, use the last commit before this date.
        # Make sure the has the exact format : MMDDYY.hhmm
        local limit
        limit=$(printf '%s-%s-%s %s:%s:59 +0000' \
            "${version:0:4}" "${version:4:2}" "${version:6:2}" \
            "${version:9:2}" "${version:11:2}")
        git -C "$dir" rev-list -1 --before="$limit" origin/HEAD
    else
        # Otherwise, the version parameter is a tag
        git -C "$dir" rev-parse --verify --quiet "$version^{commit}"
    fi
}

branch() {
    local name=$1
    local version=$2
    local dir="$ELPA/$name"
    local commit
    commit=$(commit_of "$name" "$version") || true
    [[ -n "$commit" ]] || die "$name: no commit found for version '$version'"

    git -C "$dir" checkout --quiet --force --detach "$commit"

    local pkg_version
    pkg_version=$(TZ=UTC git -C "$dir" log -1 --format=%cd \
        --date=format-local:%Y%m%d.%H%M)

    if [[ "$version" =~ ^[0-9]{8}\.[0-9]{4}$ && "$version" != "$pkg_version" ]]; then
        echo "note: $name: No commit found at date $version," \
             "will use $pkg_version instead" >&2
    fi

    printf '(define-package "%s" "%s")\n' "$name" "$pkg_version" \
        > "$dir/$name-pkg.el"
    echo "$name -> ${commit:0:12} ($pkg_version)"
}

checkout() {
    local url=$1
    local version=$2
    local name; name=$(basename "$url" .git)
    clone "$url"
    branch "$name" "$version"
    touch "$ELPA/$name/$name-autoloads.el"
}

# ---- installation ----

echo "Installing refactor, a dependency of Eglot, from ELPA..."
emacs_batch --eval "(progn
  (package-initialize)
  (unless (package-installed-p 'refactor)
    (package-refresh-contents)
    (package-install 'refactor)))"

checkout https://github.com/joaotavora/eglot.git "$EGLOT_V"
checkout https://github.com/vspinu/math-symbol-lists.git "$MATH_SYMB_V"
checkout https://github.com/emacsmirror/highlight.git "$HIGHLIGHT_V"

echo "Install lambdapi-mode ..."
VERSION=$(sed -n '/^;; Version:/{s/^;; Version: *//p;q}' lambdapi-mode.el)
TAR="lambdapi-mode-$VERSION.tar"
[[ -f "$TAR" ]] || die "$TAR not found"
# For some reason we need to add highlight and math-symbol-lists to load-path
# but not Eglot and Refactor
emacs_batch \
    --eval "(require 'package)" \
    --eval "(package-initialize)" \
    --eval "(add-to-list 'load-path \"$ELPA/highlight\")" \
    --eval "(add-to-list 'load-path \"$ELPA/math-symbol-lists\")" \
    --eval "(progn (package-activate-all) (package-install-file \"$TAR\"))"

echo "Versions installed:"
emacs_batch --eval "(progn
  (package-initialize)
  (dolist (p '(eglot math-symbol-lists highlight))
    (let ((d (cadr (assq p package-alist))))
      (message \"  %s %s\" p
               (and d (package-version-join (package-desc-version d)))))))"

echo "🎉 Installation successful."