(in-package "ZF")

(include-book "quant-rewrite")
(include-book "types")
(include-book "orders")

(definez transitive (x :all) :bool
  (forall y (implies (in y x) (subset y x))))

(definez in-rel (x :all) :relation
  (zsub p (cartesian x x) (in (car p) (cdr p)))
  :gen-in t)

(in-theory (disable in-rel))

(deftypez ordinal all
  :satisfies (and (transitive x)
                  (well-order-on x (in-rel x))))

(defthmz in-ordinal-implies-ordinal
  (implies (and (ordinalp x)
                (in y x))
           (ordinalp y)))
