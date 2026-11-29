; License: A 3-clause BSD license.  See the LICENSE file distributed with ACL2.

(in-package "ZF")

(include-book "quant-rewrite")

(defthmz pair-not-0
  (not (equal (pair a b) 0))
  :hints (("Goal" :in-theory (enable extensionality))
          (witness a)))

(defthmz in-union2
  (equal (in x (union2 a b))
         (or (in x a) (in x b)))
  :hints ((witness a b)))

(in-theory (disable union2))

(defunz inter (s)
  (zsub x (union s) (forall y (implies (in y s) (in x y))))
  :simplify t)

(defthmz in-inter
  (equal (in x (inter s))
         (and (not (equal s 0))
              (forall y (implies (in y s) (in x y)))))
  :hints ((witness (min-in s))))

(in-theory (disable inter))

(defunz inter2 (x y)
  (inter (pair x y))
  :simplify t)

(in-theory (disable inter2))

(defunz diff (x y)
  (zsub z x (not (in z y)))
  :simplify t)

(in-theory (disable diff))
