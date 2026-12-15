(lang dune 3.18)
(using dune_site 0.1)
(maintenance_intent "(latest)")
(generate_opam_files true)

(name lambdapi)
(source (github Deducteam/lambdapi))
(authors "Deducteam and friends")
(maintainers "dedukti-dev@inria.fr")
(license CECILL-2.1)

(using menhir 2.0)

(package
 (name lambdapi)
 (synopsis "Proof assistant for the λΠ-calculus modulo rewriting")
 (description

"Lambdapi is an interactive proof assistant for the λΠ-calculus modulo
rewriting. Lambdapi files use the \".lp\" file extension. The user
manual is on https://lambdapi.readthedocs.io/. Lambdapi developments,
including the standard library, can be installed by using the Opam
repository https://github.com/Deducteam/opam-lambdapi-repository/. An
extension for Emacs is available on MELPA. An extension for VSCode is
available on the VSCode Marketplace. Lambdapi features implicit
arguments, coercions, typeclasses, unification hints, a local
confluence checker and a subject-reduction checker. Proof tactics can
be defined by using rewriting rules. Lambdapi can also call external
automated theorem provers via Why3. Finally, Lambdapi can read Dedukti
files, and translate Dedukti and Lambdapi files to CPF, Dedukti, HRS,
Lambdapi, Lean and Rocq.")

 (depends
  (ocaml (>= 4.14))
  (dream-pure (>= 1.0.0))
  (dream-httpaf (>= 1.0.0))
  (dream (>= 1.0.0))
  (menhir (>= 20200624))
  (sedlex (>= 3.4))
  (alcotest :with-test)
  (timed (>= 1))
  (pratter (and (>= 5) (< 6)))
  (camlp-streams (>= 5))
  (why3 (>= 1.8))
  (yojson (>= 1.6))
  (odoc :with-doc)
  (lwt_ppx (>= 1))
  (uri (>= 1.1))
  (dune-site (>= 3.15))
  (ppx_inline_test (>= v0.16.1))
  (elpi (>= 4.1))
  (zarith (>= 1.12))
 )
 (sites (share resources))
)
