; License: A 3-clause BSD license.  See the LICENSE file distributed with ACL2.

(in-package "ZF")

(include-book "types")

(definez transitive-on (a :all r :relation) :bool
  (forall (x y z)
    (implies (and (in x a) (in y a) (in z a)
                  (in (cons x y) r)
                  (in (cons y z) r))
             (in (cons x z) r))))

(defthmz transitive-on-implies-in-cons
  (implies (and (transitive-on a r)
                (in x a) (in y a) (in z a)
                (in (cons x y) r)
                (in (cons y z) r))
           (in (cons x z) r))
  :hints ((witness (:tuple x y z)))
  :rule-classes (:rewrite :forward-chaining))

(in-theory (disable (:rewrite transitive-on-implies-in-cons)))

(defthmdz subset-implies-transitive-on
  (implies (and (transitive-on a r)
                (subset b a))
           (transitive-on b r))
  :hints ((skolemize)))

(defthmz transitive-on-inter2
  (implies (and (transitive-on a r) (transitive-on a s))
           (transitive-on a (inter2 r s)))
  :hints ((skolemize)))

(defthmz subset-pred-pred
  (implies (and (transitive-on a r)
                (in x a) (in y a)
                (in (cons y x) r))
           (subset (pred a y r) (pred a x r)))
  :hints ((skolemize)))

(in-theory (disable transitive-on))

(definez trichotomy-on (a :all r :relation) :bool
  (forall (x y)
    (implies (and (in x a) (in y a))
             (or (in (cons x y) r)
                 (in (cons y x) r)
                 (equal x y)))))

(defthmz trichotomy-on-implies-in-cons
  (implies (and (trichotomy-on a r)
                (in x a) (in y a)
                (not (in (cons x y) r))
                (not (equal x y)))
           (in (cons y x) r))
  :hints ((witness (:tuple x y)))
  :rule-classes (:rewrite :forward-chaining))

(in-theory (disable (:rewrite trichotomy-on-implies-in-cons)))

(defthmz subset-implies-trichotomy-on
  (implies (and (trichotomy-on a r) (subset b a))
           (trichotomy-on b r))
  :hints ((skolemize)))

(defthmz subset-rel-implies-trichotomy-on
  (implies (and (trichotomy-on a r) (subset r s))
           (trichotomy-on a s))
  :hints ((skolemize)
          (witness (:tuple sk0 sk1))))

(in-theory (disable trichotomy-on))

(defunz irreflexive-on (a r)
  (forall x (implies (in x a) (not (in (cons x x) r)))))

(in-theory (disable irreflexive-on))

(defunz total-order-on (a r)
  (and (transitive-on a r)
       (trichotomy-on a r)
       (irreflexive-on a r)))

(in-theory (disable total-order-on))

; f is order-preserving in a on R and S
; := forall x, y. xRy <=> (f x)S(f y)
(defunz order-preserving (f a r s)
  (forall (x y)
    (implies (and (in x a) (in y a))
             (equal (in (cons x y) r)
                    (in (cons (apply f x)
                              (apply f y))
                        s)))))

(in-theory (disable order-preserving))

(defunz isomorphic (a r b s)
  (exists f
    (and (bijective f a b)
         (order-preserving f a r s))))

(in-theory (disable isomorphic))

(defunz least (x a r)
  (and (in x a)
       (forall y (implies (and (in y a) (not (equal x y)))
                          (in (cons x y) r)))))

(in-theory (disable least))

(defunz well-order-on (a r)
  (and (total-order-on a r)
       (forall b
         (implies (and (subset b a) (not (equal b 0)))
                  (exists x (least x b r))))))

(in-theory (disable well-order-on))
