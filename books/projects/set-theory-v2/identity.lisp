(in-package "ZF")

(include-book "types")

(set-quant-mode t)

(zify id-on identity :dom a :args (a) :ran a)

(defthmz ran-id-on
  (equal (ran (id-on a)) a)
  :hints (("Goal" :in-theory (enable extensionality
                                     ran$in))
          (skolemize)
          (witness p-a.cmq sk0)))

(defthmz inverse-id-on
  (equal (inverse (id-on a))
         (id-on a))
  :hints (("Goal" :in-theory (enable extensionality))
          (skolemize)))

(defthmz injective-id-on
  (injective (id-on a))
  :hints (("Goal" :in-theory (enable injective))))

(defthmz bijective-id-on
  (bijective (id-on a) a a)
  :hints (("Goal" :in-theory (enable bijective))))
