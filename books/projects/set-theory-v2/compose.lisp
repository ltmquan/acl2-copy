(in-package "ZF")

(include-book "types")

(set-quant-mode t)

(definez compose (g :function f :function) :function
  (zsub p (cartesian (dom f) (ran g))
        (exists y (and (in (cons (car p) y) f)
                       (in (cons y (cdr p)) g))))
  :gen-in t
  :function-contract-hints
  (("Goal" :in-theory (enable funp in-funp))))

(defthmz relationp-compose
  (relationp (compose g f))
  :hints (("Goal" :in-theory (enable relationp))))

(in-theory (disable compose))

(defthmz inverse-compose
  (equal (inverse (compose g f))
         (compose (inverse f) (inverse g)))
  :hints (("Goal" :in-theory (enable extensionality))
          (skolemize)
          (witness y.9c8 sk1)
          (witness y.9ky sk1)))

(defthmz injective-compose
  (implies (and (injective f) (injective g))
           (injective (compose g f)))
  :hints (("Goal" :in-theory (enable injective))))

(defthmz subset-dom-compose
  (subset (dom (compose g f)) (dom f))
  :hints (("Goal" :in-theory (enable dom$in))
          (skolemize)))

(defthmz subset-ran-compose
  (subset (ran (compose g f)) (ran g))
  :hints (("Goal" :in-theory (enable ran$in))
          (skolemize)))

(defthmz dom-compose-when-subset
  (implies (subset (ran f) (dom g))
           (equal (dom (compose g f)) (dom f)))
  :hints (("Goal" :in-theory (enable extensionality
                                     dom$in))
          (skolemize)
          (witness a.xn8 sk1)
          (witness p-b.bdw sk2)
          (witness y.scm sk1)))

(defthmz ran-compose-when-subset
  (implies (subset (dom g) (ran f))
           (equal (ran (compose g f)) (ran g)))
  :hints (("Goal" :in-theory (enable extensionality
                                     ran$in))
          (skolemize)
          (witness a.fx6 sk1)
          (witness p-a.8fz sk2)
          (witness y.wy7 sk1)))

(defthmz apply-compose
  (implies (and (funp f) (funp g)
                (in x (dom f))
                (in (apply f x) (dom g)))
           (equal (apply (compose g f) x)
                  (apply g (apply f x))))
  :hints (("Goal" :use (:instance in-funp
                                  (f (compose g f))
                                  (p (cons x (apply g (apply f x))))))
          (witness y.3l4 (apply f x))))

(defthmz bijective-compose
  (implies (and (bijective f a b) (bijective g b c))
           (bijective (compose g f) a c))
  :hints (("Goal" :in-theory (enable bijective))))
