; License: A 3-clause BSD license.  See the LICENSE file distributed with ACL2.

(in-package "ZF")

(include-book "types")
(include-book "identity")
(include-book "compose")

(set-quant-mode t)

(definez transitive-on (a :all r :relation) :bool
  (forall (x y z)
    (implies (and (in x a) (in y a) (in z a)
                  (in (cons x y) r)
                  (in (cons y z) r))
             (in (cons x z) r))))

(defthmz transitive-on-when-subset
  (implies (and (transitive-on a r)
                (subset b a))
           (transitive-on b r))
  :hints ((skolemize)
          (witness a.6n3 (sk2 sk1 sk0))
          (witness x.pfx (:tuple sk2 sk1 sk0))))

(defthmz transitive-on-inter2
  (implies (and (transitive-on a r) (transitive-on a s))
           (transitive-on a (inter2 r s)))
  :hints ((skolemize)
          (witness x.pfx (:tuple sk2 sk1 sk0))
          (witness x.gtn (:tuple sk2 sk1 sk0))))

(defthmz subset-pred-pred-when-transitive-on
  (implies (and (transitive-on a r)
                (in x a) (in y a)
                (in (cons y x) r))
           (subset (pred a y r) (pred a x r)))
  :hints ((skolemize)
          (witness x.pfx (:tuple sk0 y x))))

(in-theory (disable transitive-on))

(definez trichotomy-on (a :all r :relation) :bool
  (forall (x y)
    (implies (and (in x a) (in y a))
             (or (in (cons x y) r)
                 (in (cons y x) r)
                 (equal x y)))))

(defthmz trichotomy-on-when-subset
  (implies (and (trichotomy-on a r) (subset b a))
           (trichotomy-on b r))
  :hints ((skolemize)
          (witness a.6n3 (sk1 sk0))
          (witness x.2bf (:tuple sk1 sk0))))

(defthmz trichotomy-on-when-subset-rel
  (implies (and (trichotomy-on a r) (subset r s))
           (trichotomy-on a s))
  :hints ((skolemize)
          (witness x.2bf (:tuple sk0 sk1))
          (witness a.l24 ((cons sk0 sk1) (cons sk1 sk0)))))

(in-theory (disable trichotomy-on))

(definez irreflexive-on (a :all r :relation) :bool
  (forall x (implies (in x a) (not (in (cons x x) r)))))

(defthmz irreflexive-on-when-subset
  (implies (and (irreflexive-on a r) (subset b a))
           (irreflexive-on b r))
  :hints ((skolemize)
          (witness a.6n3 sk0)
          (witness x.56m sk0)))

(defthmz irreflexive-on-when-subset-rel
  (implies (and (irreflexive-on a r) (subset s r))
           (irreflexive-on a s))
  :hints ((skolemize)
          (witness a.8sf (cons sk0 sk0))
          (witness x.56m sk0)))

(defthmz irreflexive-on-union2
  (equal (irreflexive-on a (union2 r s))
         (and (irreflexive-on a r)
              (irreflexive-on a s)))
  :hints (("Goal" :cases ((irreflexive-on a (union2 r s))))
          (skolemize)
          (witness x.tdx sk0)
          (witness x.56m sk0)
          (witness x.6hq sk0)))

(defthmz transitive-on-and-irreflexive-implies-not-in-cons
  (implies (and (transitive-on a r)
                (irreflexive-on a r)
                (in x a) (in y a)
                (in (cons x y) r))
           (not (in (cons y x) r)))
  :hints ((witness x.pfx (:tuple x y x))
          (witness x.56m x)))

(in-theory (disable irreflexive-on))

(definez total-order-on (a :all r :relation) :bool
  (and (transitive-on a r)
       (trichotomy-on a r)
       (irreflexive-on a r)))

(defthmz total-order-on-when-subset
  (implies (and (total-order-on a r) (subset b a))
           (total-order-on b r)))

(in-theory (disable total-order-on))

(definez least (x :all a :all r :relation) :bool
  (and (in x a)
       (forall y (implies (and (in y a) (not (equal x y)))
                          (in (cons x y) r)))))

(defthmz least-unique-when-transitive-on-irreflexive-on
  (implies (and (transitive-on a r)
                (irreflexive-on a r)
                (least x a r)
                (least y a r))
           (equal x y))
  :hints ((witness y.ym4 y)
          (witness y.kgx x)
          (witness x.pfx (:tuple x y x))
          (witness x.56m x))
  :rule-classes nil)

(defthmz least-unique-when-total-order-on
  (implies (and (total-order-on a r)
                (least x a r)
                (least y a r))
           (equal x y))
  :hints (("Goal" :in-theory (e/d (total-order-on)
                                  (least))
                  :use least-unique-when-transitive-on-irreflexive-on))
  :rule-classes nil)

(in-theory (disable least))

(definez well-order-on (a :all r :relation) :bool
  (and (total-order-on a r)
       (forall b
         (implies (and (subset b a) (not (equal b 0)))
                  (exists x (least x b r))))))

(defthmz well-order-on-implies-total-order-on
  (implies (well-order-on a r)
           (total-order-on a r)))

(defthmz well-order-on-when-subset
  (implies (and (well-order-on a r) (subset b a))
           (well-order-on b r))
  :hints ((skolemize)
          (witness b.usl sk0)))

(in-theory (disable well-order-on))

; f is order-preserving in a on R and S
; := forall x, y. xRy <=> (f x)S(f y)
(definez order-preserving (f :function a :all r :relation s :relation)
  :bool
  (forall (x y)
    (implies (and (in x a) (in y a))
             (equal (in (cons x y) r)
                    (in (cons (apply f x)
                              (apply f y))
                        s)))))

(defthmz order-preserving-when-subset
  (implies (and (order-preserving f a r s) (subset b a))
           (order-preserving f b r s))
  :hints ((skolemize)
          (witness a.6n3 (sk1 sk0))
          (witness x.34l (:tuple sk1 sk0))))

(defthmz order-preserving-inverse
  (implies (and (order-preserving f a r s) (bijective f a b))
           (order-preserving (inverse f) b s r))
  :hints (("Goal" :in-theory (enable bijective))
          (skolemize)
          (witness x.58n 
                   (:tuple (apply (inverse f) sk1)
                           (apply (inverse f) sk0)))))

(defthmz order-preserving-id-on
  (order-preserving (id-on a) a r r)
  :hints ((skolemize)))

(defthmz order-preserving-compose
  (implies (and (order-preserving f a r s)
                (order-preserving g b s u)
                (bijective f a b) 
                (bijective g b c))
           (order-preserving (compose g f) a r u))
  :hints ((skolemize)
          (witness x.34l (:tuple sk1 sk0))
          (witness x.e3h (:tuple (apply f sk1) (apply f sk0)))))

(in-theory (disable order-preserving))

(definez isomorphic (a :all r :relation b :all s :relation)
  :bool
  (exists f
    (and (bijective f a b)
         (order-preserving f a r s))))

(defthmz isomorphic-reflexive
  (isomorphic a r a r)
  :props (zfc id-on$set$prop)
  :hints ((witness f.8db (id-on a))))

(defthmz isomorphic-symmetric
  (implies (isomorphic a r b s)
           (isomorphic b s a r))
  :hints ((skolemize)
          (witness f.27z (inverse sk0))))

(defthmz isomorphic-transitive
  (implies (and (isomorphic a r b s) (isomorphic b s c u))
           (isomorphic a r c u))
  :props (zfc compose$set$prop cartesian$i1$prop cartesian$i2$prop)
  :hints ((skolemize)
          (witness f.muc (compose sk0 sk1))))

(in-theory (disable isomorphic))
