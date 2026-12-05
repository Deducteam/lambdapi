`Zed <https://zed.dev>`__
=========================

The `Lambdapi extension for Zed
<https://github.com/ciaran-matthew-dunne/zed-lambdapi>`__ provides:

* syntax highlighting, using a `tree-sitter grammar
  <https://github.com/ciaran-matthew-dunne/tree-sitter-lambdapi>`__
* diagnostics, hover (type of a symbol), go-to-definition and document
  symbols, using the Lambdapi language server
* an outline of symbols, inductive types, rules and notations
* a task ``Lambdapi: check <file>`` that runs ``lambdapi check`` on the
  current file
* indentation, bracket matching and Vim text objects

Installation
------------

The extension runs ``lambdapi lsp --standard-lsp``, so ``lambdapi`` must
be on the ``PATH`` of your login shell. If Lambdapi is installed with
Opam, make sure your shell runs ``eval $(opam env)``.

The extension is installed from its sources as a Zed dev extension, which
requires `Rust <https://www.rust-lang.org/tools/install>`__ installed
with ``rustup``:

.. code:: bash

   git clone https://github.com/ciaran-matthew-dunne/zed-lambdapi

Then, in Zed, run the command ``zed: install dev extension`` and select
the cloned directory.

Usage
-----

Open the folder containing your `lambdapi.pkg
<https://lambdapi.readthedocs.io/en/latest/module.html#package-configuration-file>`__
file as a Zed project, so that the language server finds your modules.
Zed starts language servers only in folders you trust: accept its prompt
to trust the folder. Errors are shown as diagnostics; hover a symbol to
see its type, and use Zed's go-to-definition (``F12``) to jump to its
declaration. The task ``Lambdapi: check <file>`` (command ``task:
spawn``) type-checks the current file in a terminal.

Unicode characters can be entered with the `unikodo
<https://github.com/Deducteam/unikodo>`__ extension for Zed, which
completes LaTeX macro names (``\to``, ``\lambda``, ``\forall``, ...) into
the corresponding characters.
