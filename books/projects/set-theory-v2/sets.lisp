; License: A 3-clause BSD license.  See the LICENSE file distributed with ACL2.

(in-package "ZF")

(include-book "quant-rewrite")

(set-quant-mode t)

(defthmz pair-not-0
  (not (equal (pair a b) 0))
  :hints (("Goal" :in-theory (enable extensionality))
          (witness qld a)))

(defthmz in-union2
  (equal (in x (union2 a b))
         (or (in x a) (in x b)))
  :hints ((skolemize)
          (witness hwl a)
          (witness hwl b)))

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
  :hints ((skolemize)
          (witness zyt (min-in s))
          (witness cvk (min-in s))))

(in-theory (disable inter))

(defunz inter2 (x y)
  (inter (pair x y))
  :gen-in t)

(defthmz inter2-commute
  (equal (inter2 x y)
         (inter2 y x))
  :hints (("Goal" :in-theory (enable extensionality))
          (skolemize)
          (witness q78 (y x))
          (witness ufw (x y))))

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
  :hints ((witness f47 (min-in x))))

(defthmz subset-implies-equal
  (implies (and (subset x y)
                (subset y x))
           (equal x y))
  :hints (("Goal" :in-theory (enable extensionality)))
  :rule-classes :forward-chaining)

(defthmz subset-reflexive
  (subset x x)
  :hints ((skolemize)))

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
  :hints ((skolemize)))

(defthmz subset-inter2-2
  (subset (inter2 x y) y)
  :hints ((skolemize)))

(defthmz subset-diff
  (subset (diff x y) x)
  :hints ((skolemize)))

(in-theory (disable subset))

(defthmdz in-when-in-min-in-diff
  (implies (and (in z (min-in (diff b a)))
                (in z b))
           (in z a)))

(defthmdz in-min-in-when-subset
  (implies (and (subset a b) (not (equal a 0)))
           (in (min-in a) b))
  :hints ((witness elp (min-in a))))

(defthmz not-in-when-in-diff
  (implies (in x (diff y z))
           (not (in x z))))

(defthmz diff-nonempty-when-proper-subset
  (implies (and (subset a b) (not (equal a b)))
           (not (equal (diff b a) 0)))
  :hints (("Goal" :in-theory (enable extensionality))
          (skolemize)
          (witness h98 sk0)))

(defthmz in-min-in-diff-2
  (equal (in (min-in (diff b a)) a)
         (and (equal (diff b a) 0) (in 0 a)))
  :hints (("Goal" :in-theory (enable in-min-in-when-subset)
                  :cases ((equal (diff b a) 0)))
          (have (in (min-in (diff b a)) (diff b a)))))

(defthmz in-min-in-diff-1
  (implies (and (subset a b) (not (equal a b)))
           (in (min-in (diff b a)) b))
  :hints (("Goal" :use (:instance in-min-in-when-subset
                                  (a (diff b a))))))

(defthmz in-irreflexive
  (not (in x x))
  :hints (("Goal" :use ((:instance min-in-1 (z (singleton x)))
                        (:instance min-in-2 (z (singleton x)) (a x))))))

(defthmdz inter2-not-in-both
  (implies (in (inter2 a b) a)
           (not (in (inter2 a b) b)))
  :hints (("Goal" :use (:instance in-irreflexive (x (inter2 a b)))
                  :in-theory (disable in-irreflexive))))
