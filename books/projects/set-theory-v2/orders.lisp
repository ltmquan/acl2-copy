; License: A 3-clause BSD license.  See the LICENSE file distributed with ACL2.

(in-package "ZF")

; Orders: total orders, order-preserving maps, isomorphism, least
; elements and well-orders.

(include-book "functions")

(defunz transitive-on (a r)
  (forall (x y z)
    (implies (and (in x a) (in y a) (in z a)
                  (in (cons x y) r)
                  (in (cons y z) r))
             (in (cons x z) r))))

(in-theory (disable transitive-on))

(defunz trichotomy-on (a r)
  (forall (x y)
    (implies (and (in x a) (in y a))
             (or (in (cons x y) r)
                 (in (cons y x) r)
                 (equal x y)))))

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
    (and (bijectivep f a b)
         (order-preserving f a r s))))

(in-theory (disable isomorphic))

(defunz leastp (x a r)
  (and (in x a)
       (forall y (implies (and (in y a) (not (equal x y)))
                          (in (cons x y) r)))))

(in-theory (disable leastp))

(defunz well-order-on (a r)
  (and (total-order-on a r)
       (forall b
         (implies (and (subset b a) (not (equal b 0)))
                  (exists x (leastp x b r))))))

(in-theory (disable well-order-on))
