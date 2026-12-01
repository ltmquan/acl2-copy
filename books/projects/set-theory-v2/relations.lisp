; License: A 3-clause BSD license.  See the LICENSE file distributed with ACL2.

(in-package "ZF")

(include-book "sets")

(set-quant-mode t)

(defunz cartesian (a b)
  (union (zimg x a (zimg y b (cons x y))))
  :gen-in t)

(in-theory (disable cartesian))

(defunz relationp (r)
  (forall p
    (implies (in p r)
             (consp p))))

(defthmz in-relationp
  (implies (and (relationp r) (in x r))
           (consp x))
  :hints ((witness p.n66 x))
  :rule-classes :forward-chaining)

(in-theory (disable relationp))

(defunz dom (r)
  (zimg p (zsub q r (consp q)) (car p))
  :gen-in t)

(defunz ran (r)
  (zimg p (zsub q r (consp q)) (cdr p))
  :gen-in t)

(defthmz in-dom-when-in-cons
  (implies (in (cons x y) r)
           (in x (dom r)))
  :hints ((witness p.pxs (cons x y))))

(defthmz in-ran-when-in-cons
  (implies (in (cons x y) r)
           (in y (ran r)))
  :hints ((witness p.fyq (cons x y))))

(in-theory (disable dom ran dom$in ran$in))

(defunz inverse (r)
  (zimg p (zsub q r (consp q)) (cons (cdr p) (car p)))
  :gen-in t)

(defthmz relationp-inverse
  (relationp (inverse r))
  :hints (("Goal" :in-theory (enable relationp))
          (skolemize)))

(in-theory (disable inverse))

(defthmz in-cons-inverse
  (equal (in (cons x y) (inverse r))
         (in (cons y x) r)))

(defthmz in-dom-inverse
  (equal (in x (dom (inverse r)))
         (in x (ran r)))
  :hints (("Goal" :in-theory (enable dom$in ran$in))
          (quant-rewrite)))

(defthmz in-ran-inverse
  (equal (in y (ran (inverse r)))
         (in y (dom r)))
  :hints (("Goal" :in-theory (enable dom$in ran$in))
          (quant-rewrite)))

(defthmz dom-inverse
  (equal (dom (inverse r))
         (ran r))
  :hints (("Goal" :in-theory (enable extensionality))
          (skolemize)))

(defthmz ran-inverse
  (equal (ran (inverse r))
         (dom r))
  :hints (("Goal" :in-theory (enable extensionality))
          (skolemize)))

(defthmz inverse-inverse
  (implies (relationp r)
           (equal (inverse (inverse r))
                  r))
  :hints (("Goal" :in-theory (enable extensionality))
          (skolemize)))

(defunz restrict (f c)
  (zsub p f (and (consp p) (in (car p) c)))
  :gen-in t)

(in-theory (disable restrict))

(defunz ran-restrict (f c)
  (ran (restrict f c))
  :gen-in t)

(in-theory (disable ran-restrict))

(defunz pred (a x r)
  (zsub y a (in (cons y x) r))
  :gen-in t)
    
(in-theory (disable pred))
