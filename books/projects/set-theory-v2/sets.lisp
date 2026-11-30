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
  :hints ((witness a b) (skolemize)))

(in-theory (disable union2))

(defthmz in-singleton
  (equal (in a (singleton x))
         (equal a x)))

(defthmz singleton-not-0
  (not (equal (singleton x) 0)))

(defthmz in-insert
  (equal (in a (insert x s))
         (or (equal a x) (in a s))))

(in-theory (disable singleton insert))

(defunz inter (s)
  (zsub x (union s) (forall y (implies (in y s) (in x y))))
  :gen-in t)

(defthmz in-inter
  (equal (in x (inter s))
         (and (not (equal s 0))
              (forall y (implies (in y s) (in x y)))))
  :hints ((witness (min-in s)) (skolemize)))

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
  (subset 0 x)
  :hints ((skolemize)))

(defthmdz subset-of-0
  (equal (subset x 0)
         (equal x 0))
  :hints ((witness (min-in x))))

(defthmz subset-implies-equal
  (implies (and (subset x y)
                (subset y x))
           (equal x y))
  :hints (("Goal" :in-theory (enable extensionality)))
  :rule-classes :forward-chaining)

(defthmz subset-reflexive
  (subset x x)
  :hints ((skolemize)))

(defthmz subset-implies-in
  (implies (and (subset x y) (in a x))
           (in a y))
  :hints ((witness a))
  :rule-classes (:rewrite :forward-chaining))

(in-theory (disable (:rewrite subset-implies-in)))

(defthmz subset-transitive
  (implies (and (subset x y) (subset y z))
           (subset x z))
  :rule-classes (:rewrite :forward-chaining)
  :hints ((skolemize)))

(defthmz subset-powerset
  (implies (subset x y)
           (subset (powerset x) (powerset y)))
  :hints ((skolemize)))

(defthmz subset-inter2-1
  (subset (inter2 x y) x)
  :hints ((skolemize))
  :rule-classes (:rewrite 
                 (:forward-chaining :trigger-terms ((inter2 x y)))))

(defthmz subset-inter2-2
  (subset (inter2 x y) y)
  :hints ((skolemize))
  :rule-classes (:rewrite
                 (:forward-chaining :trigger-terms ((inter2 x y)))))

(in-theory (disable subset))

(defthmz in-when-in-min-in-diff
  (implies (and (in z (min-in (diff b a)))
                (in z b))
           (in z a))
  :hints (("Goal" :cases ((in z a)))))
