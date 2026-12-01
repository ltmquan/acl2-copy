(in-package "ZF")

(include-book "quant-rewrite")
(include-book "types")
(include-book "orders")

(set-quant-mode t)

(definez transitive (x :all) :bool
  (forall y (implies (in y x) (subset y x))))

(defthmz transitive-inter2
  (implies (and (transitive x) (transitive y))
           (transitive (inter2 x y)))
  :hints ((skolemize)
          (witness y.3re sk0)
          (witness y.uj8 sk0)
          (witness a.rlq sk1)
          (witness a.sb7 sk1)))

(defthmz transitive-insert
  (implies (transitive x)
           (transitive (insert x x)))
  :hints ((skolemize)
          (witness y.3re sk0)
          (witness a.rlq sk1)))

(in-theory (disable transitive))

(definez in-rel (x :all) :relation
  (zsub p (cartesian x x) (in (car p) (cdr p)))
  :gen-in t)

(in-theory (disable in-rel))

(deftypez ordinal all
  :satisfies (and (transitive x)
                  (well-order-on x (in-rel x))))

;;; ordinal x and y in x => ordinal y

(defthmz in-irreflexive
  (not (in x x))
  :hints (("Goal" :use ((:instance min-in-1 (z (singleton x)))
                        (:instance min-in-2 (z (singleton x)) (a x))))))

(defthmz not-in-when-in-transitive
  (implies (and (transitive x) (in y x))
           (not (in x y)))
  :hints ((witness y.3re y)
          (witness a.ulk x)))

(defthmz in-transitive-when-total-order-on
  (implies (and (total-order-on x (in-rel x))
                (in u x) (in v x) (in w x)
                (in u v) (in v w))
           (in u w))
  :hints (("Goal" :in-theory (enable total-order-on))
          (witness x.nly (:tuple u v w))))

(defthmz in-trichotomy-when-total-order-on
  (implies (and (total-order-on x (in-rel x))
                (in u x) (in v x)
                (not (in u v)) (not (equal u v)))
           (in v u))
  :hints (("Goal" :in-theory (enable total-order-on))
          (witness x.pkl (:tuple u v))))

(defthmz least-min-in-when-total-order-on
  (implies (and (total-order-on a (in-rel a))
                (subset b a) (not (equal b 0)))
           (least (min-in b) b (in-rel a)))
  :hints (("Goal" :in-theory (enable least))
          (skolemize)
          (witness a.6n3 ((min-in b) sk0))))

(defthmz well-order-on-in-rel-when-total-order-on
  (implies (total-order-on a (in-rel a))
           (well-order-on a (in-rel a)))
  :hints (("Goal" :in-theory (enable well-order-on))
          (skolemize)
          (witness x.dww (min-in sk0))))

(defthmz in-ordinal-implies-transitive
  (implies (and (ordinalp x)
                (in y x))
           (transitive y))
  :hints (("Goal" :in-theory (enable well-order-on))
          (skolemize)
          (witness y.3re (y sk0))
          (witness a.ulk sk0)
          (witness a.rlq sk1)))

(defthmz in-ordinal-implies-total-order-on
  (implies (and (ordinalp x)
                (in y x))
           (total-order-on y (in-rel y)))
  :hints (("Goal" :in-theory (enable well-order-on)
                  :expand (total-order-on y (in-rel y)))
          (skolemize)
          (witness y.3re y)
          (witness a.ulk (sk2 sk1 sk0))))

(defthmz in-ordinal-implies-ordinal
  (implies (and (ordinalp x)
                (in y x))
           (ordinalp y))
  :hints (("Goal" :in-theory (disable ordinalp)
                  :expand (ordinalp y))))

;;; ordinal x => ordinal (x ∪ {x})

(defthmz total-order-on-insert-in-rel
  (implies (and (total-order-on x (in-rel x)) (transitive x))
           (total-order-on (insert x x) (in-rel (insert x x))))
  :hints (("Goal" :expand (total-order-on (insert x x)
                                          (in-rel (insert x x))))
          (skolemize)))

(defthmz ordinalp-insert
  (implies (ordinalp x)
           (ordinalp (insert x x))))

;;; ordinal x and ordinal y => ordinal (x ∩ y)

(defthmz total-order-on-in-rel-when-subset
  (implies (and (subset y x) (total-order-on x (in-rel x)))
           (total-order-on y (in-rel y)))
  :hints (("Goal" :expand ((total-order-on y (in-rel y))))
          (skolemize)
          (witness a.ulk (sk2 sk1 sk0))))

(defthmz ordinalp-when-transitive-subset
  (implies (and (ordinalp x)
                (transitive y)
                (subset y x))
           (ordinalp y)))

(defthmz ordinalp-inter2
  (implies (and (ordinalp x) (ordinalp y))
           (ordinalp (inter2 x y)))
  :hints ((have (subset (inter2 x y) x))))

;;; ordinal a and ordinal b and a ⊂ b => a ∈ b

(defthmz subset-min-in-diff
  (implies (and (transitive b)
                (subset a b)
                (not (equal a b)))
           (subset (min-in (diff b a)) a))
  :hints (("Goal" :in-theory (enable in-when-in-min-in-diff))
          (skolemize)))

(defthmz min-in-diff-when-proper-subset-ordinal
  (implies (and (ordinalp a)
                (ordinalp b)
                (subset a b)
                (not (equal a b)))
           (equal (min-in (diff a b)) a))
  :hints (("Goal" :in-theory (enable extensionality))
          ;(skolemize)
          ))

(defthmz in-when-proper-subset-ordinal
  (implies (and (ordinalp a)
                (ordinalp b)
                (subset a b)
                (not (equal a b)))
           (in a b)))
