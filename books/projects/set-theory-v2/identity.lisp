(in-package "ZF")

(include-book "types")

(zify id-on identity :dom a :args (a) :ran a)

(defthmz ran-id-on
  (equal (ran (id-on a)) a))
