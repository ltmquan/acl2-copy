; License: A 3-clause BSD license.  See the LICENSE file distributed with ACL2.

; Small examples of the quant-rewrite hint (see quant-rewrite.lisp).

(in-package "ZF")

(include-book "sets")

(set-quant-mode t)

; The forall becomes a generated function, qr-example$q1.  At the stable goal,
; with C = (subset (inter2 a b) c) and N = (qr-example$q1 a b c):
;
;   1. Planning.  The body of subset at C, (implies (in y (inter2 a b))
;      (in y c)), is rewritten with inter2$in to (implies (and (in y a)
;      (in y b)) (in y c)).  No law applies.  The body matches qr-example$q1
;      in zq-table, so C' is N.
;   2. Replacement.  Equality-substitute-clause gives (equal N N), which is
;      true, and the justification goal (implies (not (equal C N)) clause).
;   3. Justification.  The goal is split on C.  With C true, the :use hint is
;      the definitions of subset and qr-example$q1 and subset-necc at the
;      witness of N; with C false, the definitions and qr-example$q1-necc at
;      the witness of subset.  Zqr-beta-cp puts the bodies at the witnesses,
;      generalize-termlist-cp makes the calls and witnesses variables, and
;      ACL2 finishes with inter2$in.

(defthmz qr-example
  (equal (subset (inter2 a b) c)
         (forall y (implies (and (in y a) (in y b)) (in y c))))
  :hints ((quant-rewrite)))

; Here the forall is a hypothesis, so the body of subset is rewritten under
; it: its conclusion (in y c) becomes t, so the body is t, with no bound
; variable left, and C' is t.

(defthmz qr-example-hyp
  (implies (forall y (implies (and (in y a) (in y b)) (in y c)))
           (subset (inter2 a b) c))
  :hints ((quant-rewrite)))
