;;; lambdapi-smie.el --- Indentation for lambdapi -*- lexical-binding: t; -*-
;; SPDX-License-Identifier: CECILL-2.1
;;; Commentary:
;;
;;; Code:
(require 'lambdapi-vars)
(require 'smie)

;; Lists of keywords
(defconst lambdapi--tactics
  '("admit"
    "all_hyps"
    "apply"
    "assume"
    "assumption"
    "fail"
    "first_hyp"
    "focus"
    "generalize"
    "have"
    "induction"
    "napply"
    "orelse"
    "refine"
    "reflexivity"
    "remove"
    "repeat"
    "rewrite"
    "set"
    "simplify"
    "solve"
    "symmetry"
    "try"
    "why3")
  "Proof tactics.")
(defconst lambdapi--queries
  '("assert"
    "assertnot"
    "compute"
    "print"
    "proofterm"
    "search"
    "type")
  "Queries.")
(defconst lambdapi--cmds
  (append
   '("builtin"
     "coerce_rule"
     "debug"
     "flag"
     "inductive"
     "notation"
     "open"
     "prover"
     "prover_timeout"
     "require"
     "rule"
     "symbol"
     "unif_rule"
     "verbose")
   lambdapi--queries)
  "Commands at top level.")

(defconst lambdapi-smie-bnf
  '((ident)
      (env (term)
           (env ";" term))
      (rw-patt)
      (implicit_args)
      (args (ident)
            ;; structured definition of implicit_args 
            ;; introduces a precedence cycle between .] < .;
            (implicit_args)
            ("(" ident ":" term ")"))
      (simplify-args (ident)
             (rule "off"))
      (term ("TYPE")
             ("_")
             (ident)
             ("?" ident "[" env "]")
             ("$" ident "[" env "]")
             ("`" args "," term)
             (term "→" term)
             ("λ" args "," term)
             ("Π" args "," term)
             ("let" args ":" term "≔" term "in" term)
             ("let" args "≔" term "in" term))
      (equation (term "≡" term))
      (typing (term ":" term))
      (assert (equation) (typing))
      (print ("verbose")
             ("debug")
             ("flag")
             ("prover")
             ("prover_timeout")
             (ident)
             ("unif_rule")
             ("coerce_rule")
             ("builtin")
             ("notation"))
      (query ("assert" args "⊢" assert)
             ("assertnot" args "⊢" assert)
             ("compute" term)
             ("debug" ident)
             ("flag" ident "on")
             ("flag" ident "off")
             ("print" print)
             ("proofterm")
             ("prover" ident)
             ("prover_timeout" ident)
             ("search" term)
             ("type" term)
             ("verbose" ident))
      (tactic (query)
              ("all_hyps" term)
              ("apply" term)
              ("assume" term)
              ("assumption")
              ("change" term)
              ("eval" term)
              ("fail")
              ("first_hyp" term)
              ("focus" term)
              ("generalize" ident)
              ("have" ident ":" term)
              ("induction")
              ("napply" term term)
              ("orelse" tactic)
              ("refine" term)
              ("reflexivity")
              ("remove" ident)
              ("repeat" tactic)
              ("rewrite" "[" rw-patt "]")
              ("set" ident "≔" term)
              ("simplify" simplify-args)
              ("solve")
              ("symmetry")
              ("try" tactic)
              ("why3"))
      (step (tactic) (step "{" proof "}"))
      (proof (step) (step ";" proof))
      (modifiers ("associative" modifiers)
                 ("commutative" modifiers)
                 ("constant" modifiers)
                 ("injective" modifiers)
                 ("instance" modifiers)
                 ("opaque" modifiers)
                 ("private" modifiers)
                 ("protected" modifiers)
                 ("sequential" modifiers)
                 ("typeclass" modifiers))
      (constructor (args ":" term))
      (constructors (constructor) (constructors "|" constructor))
      (inductive (args ":" term "≔" constructors))
      (inductives (inductive) (inductives "with" inductive))
      (rule (term "↪" term))
      (rules (rule) (rules "with" rule))
      (unif-rule-rhs (equation) (unif-rule-rhs ";" equation))
      (open-command ("open" ident))
      (popen   ("private" open-command)
               (open-command))
      (reqopen ("require" ident)
               ("require" ident "as" ident)
               ("require" open-command)
               (open-command)
               ("require" popen)
               (popen))
      (proofbody ("begin" proof "abort")
                 ("begin" proof "admitted")
                 ("begin" proof "end"))
      (command (reqopen)
               (query)
               (modifiers "symbol" args ":" term)
               (modifiers "symbol" args ":" term "≔" term)
               (modifiers "symbol" args ":" term "≔" proofbody)
               (modifiers "inductive" inductive)
               ("builtin" ident "≔" term)
               ("notation" ident "infix" "left" term)
               ("notation" ident "infix" "right" term)
               ("notation" ident "infix" term)
               ("notation" ident "prefix" term)
               ("notation" ident "postfix" term)
               ("notation" ident "quantifier")
               ("rule" rules)
               ("coerce_rule" rule)
               ("unif_rule" equation "↪" "[" unif-rule-rhs "]"))
      (commands (command) (commands ";" command))))

(defconst lambdapi--smie-prec
  (smie-prec2->grammar
   (smie-bnf->prec2
    lambdapi-smie-bnf
    '((assoc "|"))
    '((assoc "with"))
    '((assoc ";"))
    '((assoc "coerce_rule") (assoc "↪"))
    '((assoc "≡") (assoc "↪"))
    '((assoc "unif_rule") (assoc "≡"))
    '((assoc ",") (assoc "in") (assoc "→"))
    '((assoc "begin") (assoc ";"))
  )))

(defun lambdapi--smie-forward-token ()
  "Forward lexer for Lambdapi."
  (forward-comment (point-max))
  (if (memq (char-after) '(?{ ?}))
      (progn (forward-char 1) (string (char-before)))
    (smie-default-forward-token)))

(defun lambdapi--smie-backward-token ()
  "Backward lexer for Lambdapi."
  (forward-comment (- (point)))
  (if (memq (char-before) '(?{ ?}))
      (progn (forward-char -1) (string (char-after)))
    (smie-default-backward-token)))

(defun lambdapi--smie-rules (kind token)
  "Indentation rule for case KIND and token TOKEN."
  (pcase (cons kind token)
    (`(:elem . basic) 0)

    (`(:after . "begin") lambdapi-indent-basic)
    (`(:before . "end") (smie-rule-parent))
    (`(:after . ":") lambdapi-indent-basic)
    (`(:after . ,(or "require" "open")) lambdapi-indent-basic)
    (`(:before . "with") (smie-rule-parent))
    (`(:before . "{") (smie-rule-parent lambdapi-indent-basic))
))

(provide 'lambdapi-smie)
;;; lambdapi-smie.el ends here
