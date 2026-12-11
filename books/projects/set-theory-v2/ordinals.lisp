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
  :hints ((skolemize)))

(defthmz transitive-insert
  (implies (transitive x)
           (transitive (insert x x)))
  :hints ((skolemize)))

(in-theory (disable transitive))

(definez in-rel (x :all) :relation
  (zsub p (cartesian x x) (in (car p) (cdr p)))
  :gen-in t)

(in-theory (disable in-rel))

(deftypez ordinal all
  :satisfies (and (transitive x)
                  (well-order-on x (in-rel x))))

;;; ordinal x and y in x => ordinal y

(defthmz in-transitive-when-total-order-on
  (implies (and (total-order-on x (in-rel x))
                (in u x) (in v x) (in w x)
                (in u v) (in v w))
           (in u w))
  :hints (("Goal" :in-theory (enable total-order-on))
          (witness nly (:tuple u v w))))

(defthmz in-trichotomy-when-total-order-on
  (implies (and (total-order-on x (in-rel x))
                (in u x) (in v x)
                (not (in u v)) (not (equal u v)))
           (in v u))
  :hints (("Goal" :in-theory (enable total-order-on))
          (witness pkl (:tuple u v))))

(defthmz least-min-in-when-total-order-on
  (implies (and (total-order-on a (in-rel a))
                (subset b a) (not (equal b 0)))
           (least (min-in b) b (in-rel a)))
  :hints (("Goal" :in-theory (enable least))
          (skolemize)
          (witness fn3 (min-in b))))

(defthmz well-order-on-in-rel-when-total-order-on
  (implies (total-order-on a (in-rel a))
           (well-order-on a (in-rel a)))
  :hints (("Goal" :in-theory (enable well-order-on))
          (skolemize)
          (witness dww (min-in sk0))))

(defthmz in-ordinal-implies-transitive
  (implies (and (ordinalp x)
                (in y x))
           (transitive y))
  :hints (("Goal" :in-theory (enable well-order-on))
          (skolemize)))

(defthmz in-ordinal-implies-total-order-on
  (implies (and (ordinalp x)
                (in y x))
           (total-order-on y (in-rel y)))
  :hints (("Goal" :in-theory (enable well-order-on)
                  :expand (total-order-on y (in-rel y)))
          (skolemize)))

(defthmz in-ordinal-implies-ordinal
  (implies (and (ordinalp x)
                (in y x))
           (ordinalp y))
  :hints (("Goal" :in-theory (disable ordinalp)
                  :expand (ordinalp y)))
  :rule-classes (:rewrite :forward-chaining))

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
          (skolemize)))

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
  (implies (transitive b)
           (subset (min-in (diff b a)) a))
  :hints (("Goal" :in-theory (e/d (in-when-in-min-in-diff)
                                  (diff$in)))
          (skolemize)
          ;; here, we need (in sk0 b) to use in-when-min-in-diff.
          ;; since we have (in sk0 (min-in (diff b a))), we need
          ;; (subset (min-in (diff b a)) b), which we can get via
          ;; transitivity of b and the fact that
          ;; (in (min-in (diff b a)) b).
          ;; That fact is via (subset (diff b a) b).
          (have (subset (diff b a) b))
          (witness keb (min-in (diff b a)))
          (have (subset (min-in (diff b a)) b))
          (witness mxn (min-in (diff b a)))))

(defthmz subset-of-min-in-diff-when-total-order-on
  (implies (and (transitive a)
                (total-order-on b (in-rel b))
                (subset a b)
                (not (equal a b)))
           (subset a (min-in (diff b a))))
  :hints (("Goal" :in-theory (enable in-min-in-when-subset))
          (skolemize)
          ;; here, we want to use trichotomy using total order of b.
          ;; let m := (min-in (diff b a))
          ;; this means we need (not (equal sk0 m)) and (not (in m sk0)).
          ;; the first, we use a have fact. the second, we know
          ;; (not (in m a)), so we need (subset sk0 a)
          (have (not (equal sk0 (min-in (diff b a))))
                (subset sk0 a))
          (witness j8l (min-in (diff b a)))))

(defthmz min-in-diff-when-proper-subset-ordinal
  (implies (and (ordinalp a)
                (ordinalp b)
                (subset a b)
                (not (equal a b)))
           (equal (min-in (diff b a)) a))
  :hints (("Goal" :in-theory (enable extensionality))))

(defthmz in-when-proper-subset-ordinal
  (implies (and (ordinalp a)
                (ordinalp b)
                (subset a b)
                (not (equal a b)))
           (in a b))
  :props (zfc diff$set$prop)
  :hints (("Goal" :use (min-in-diff-when-proper-subset-ordinal
                        in-min-in-diff-1))))

;; ordinal trichotomy

(defthmz in-trichotomy-when-ordinal
  (implies (and (ordinalp a) (ordinalp b)
                (not (in a b))
                (not (equal a b)))
           (in b a))
  :props (zfc inter$set$prop diff$set$prop)
  :hints (("Goal" :cases ((equal (inter2 a b) b) (equal (inter2 a b) a))
                  :use (:instance in-irreflexive (x (inter2 a b)))
                  :in-theory (disable in-irreflexive))))

;; ordinal transitive

(defthmz in-transitive-when-ordinal
  (implies (and (in x y) (in y z)
                (ordinalp z))
           (in x z)))
