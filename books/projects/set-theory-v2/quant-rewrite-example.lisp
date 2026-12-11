; License: A 3-clause BSD license.  See the LICENSE file distributed with ACL2.

; Small examples of the quant-rewrite hint (see quant-rewrite.lisp).

(in-package "ZF")

(include-book "sets")

(set-quant-mode t)

(defthmz qr-example
  (equal (subset (inter2 a b) c)
         (forall y (implies (and (in y a) (in y b)) (in y c))))
  :hints ((quant-rewrite))
  )
