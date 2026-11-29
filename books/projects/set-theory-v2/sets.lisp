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

(defthmz in-singleton
  (equal (in a (singleton x))
         (equal a x))
  :hints (("Goal" :in-theory (enable singleton))))

(defthmz singleton-not-0
  (not (equal (singleton x) 0))
  :hints (("Goal" :in-theory (enable singleton))))

(defthmz in-insert
  (equal (in a (insert x s))
         (or (equal a x) (in a s)))
  :hints (("Goal" :in-theory (enable insert))))

(in-theory (disable singleton insert))

(defunz inter (s)
  (zsub x (union s) (forall y (implies (in y s) (in x y))))
  :gen-in t)

(defthmz in-inter
  (equal (in x (inter s))
         (and (not (equal s 0))
              (forall y (implies (in y s) (in x y)))))
  :hints ((witness (min-in s))))

(in-theory (disable inter))

(defunz inter2 (x y)
  (inter (pair x y))
  :gen-in t)

(in-theory (disable inter2))

(defunz diff (x y)
  (zsub z x (not (in z y)))
  :gen-in t)

(in-theory (disable diff))

(defthmz subset-0
  (subset 0 x))

(defthmz subset-reflexive
  (subset x x))

(defthmz in-subset
  (implies (and (subset x y) (in a x))
           (in a y))
  :hints ((witness a)))

(defthmz subset-transitive
  (implies (and (subset x y) (subset y z))
           (subset x z)))

(defthmz subset-powerset
  (implies (subset x y)
           (subset (powerset x) (powerset y))))
