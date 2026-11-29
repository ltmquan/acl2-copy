; License: A 3-clause BSD license.  See the LICENSE file distributed with ACL2.

(in-package "ZF")

(include-book "sets")

(defunz cartesian (a b)
  (union (zimg x a (zimg y b (cons x y))))
  :gen-in t)

(in-theory (disable cartesian))

(defunz relationp (r)
  (forall p
    (implies (in p r)
             (consp p))))

(defthmdz in-relationp
  (implies (and (relationp r) (in x r))
           (consp x))
  :hints ((witness x))
  :rule-classes :forward-chaining)

(in-theory (disable relationp))

(defunz dom (r)
  (zimg p (zsub q r (consp q)) (car p))
  :gen-in t)

(defunz ran (r)
  (zimg p (zsub q r (consp q)) (cdr p))
  :gen-in t)

(defthmz in-dom-intro
  (implies (in (cons x y) r)
           (in x (dom r)))
  :hints ((witness (cons x y))))

(defthmz in-ran-intro
  (implies (in (cons x y) r)
           (in y (ran r)))
  :hints ((witness (cons x y))))

(in-theory (disable dom ran dom$in ran$in))

(defunz inverse (r)
  (zimg p (zsub q r (consp q)) (cons (cdr p) (car p)))
  :gen-in t)

(in-theory (disable inverse))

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
