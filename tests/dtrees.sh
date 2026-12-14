#!/bin/sh

set -uf

echo '############ test decision-tree ############'

ko() { printf '\033[31mKO\033[0m %s\n' $1; exit 1; }

ok() { printf '\033[32mOK\033[0m %s\n' $1; }

test_sym() {
    lambdapi decision-tree -v 0 -w ${2:-} $1 > /tmp/dtree.dot 2>/dev/null
    if [ "$?" = 1 ] || [ -z /tmp/dtree.dot ]; then ko "$1"; else ok "$1"; fi
}

test_sym 'tests.OK.natural.+'

# Escaped identifier with no rule
test_sym 'tests.OK.Escaped.{|KIND|}'

# Escaped identifier with dots and no rule
test_sym 'tests.OK.Escaped.{|KIND.OF.BLUE|}'

# Escaped identifier with rules
test_sym 'tests.OK.Escaped.{|_set|}'

# Ghost symbol
test_sym 'tests.OK.unif_hint.≡' --ghost
