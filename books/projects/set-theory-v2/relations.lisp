; License: A 3-clause BSD license.  See the LICENSE file distributed with ACL2.

(in-package "ZF")

; Relations: products, domain, range, inverse, restriction and pred.

(include-book "sets")

(defunz cartesian (a b)
  (union (zimg x a (zimg y b (cons x y)))))

(defthmz in-cartesian
  (equal (in x (cartesian a b))
         (and (consp x)
              (in (car x) a)
              (in (cdr x) b)))
  :hints ((witness (zimg y b (cons (car x) y)) (cdr x))))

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
  (zimg p (zsub q r (consp q)) (car p)))

(defthmz in-dom-implies-in-cons-lemma
  (implies (and (consp p) (in p r))
           (exists y (in (cons (car p) y) r)))
  :hints ((witness (cdr p))))

(defthmz in-dom-implies-in-cons
  (implies (in x (dom r))
           (exists y (in (cons x y) r))))

(defthmz in-cons-implies-in-dom
  (implies (in (cons x y) r)
           (in x (dom r)))
  :hints ((witness (cons x y))))

(defthmdz in-dom
  (equal (in x (dom r))
         (exists y (in (cons x y) r)))
  :hints (("Goal" :in-theory (disable dom)
                  :cases ((in x (dom r))))))

(in-theory (disable dom))

(defunz ran (r)
  (zimg p (zsub q r (consp q)) (cdr p)))

(defthmz in-ran-implies-in-cons-lemma
  (implies (and (consp p) (in p r))
           (exists x (in (cons x (cdr p)) r)))
  :hints ((witness (car p))))

(defthmz in-ran-implies-in-cons
  (implies (in y (ran r))
           (exists x (in (cons x y) r))))

(defthmz in-cons-implies-in-ran
  (implies (in (cons x y) r)
           (in y (ran r)))
  :hints ((witness (cons x y))))

(defthmdz in-ran
  (equal (in y (ran r))
         (exists x (in (cons x y) r)))
  :hints (("Goal" :in-theory (disable ran)
                  :cases ((in y (ran r))))))

(in-theory (disable ran))

(defunz inverse (r)
  (zimg p (zsub q r (consp q)) (cons (cdr p) (car p))))

(defthmz in-inverse
  (equal (in x (inverse r))
         (and (consp x)
              (in (cons (cdr x) (car x)) r)))
  :hints ((witness (cons (cdr x) (car x)))))

(in-theory (disable inverse))

(defunz restrict (f c)
  (zsub p f (and (consp p) (in (car p) c))))

(in-theory (disable restrict))

(defunz ran-restrict (f c)
  (ran (restrict f c)))

(defthmz in-ran-restrict-implies-in-cons-lemma
  (implies (and (in x c) (in (cons x y) f))
           (exists z (and (in z c) (in (cons z y) f))))
  :hints ((witness x)))

(defthmz in-ran-restrict-implies-in-cons
  (implies (in y (ran-restrict f c))
           (exists x (and (in x c)
                          (in (cons x y) f))))
  :hints (("Goal" :in-theory (enable in-ran restrict))))

(defthmz in-cons-implies-in-ran-restrict
  (implies (and (in x c) (in (cons x y) f))
           (in y (ran-restrict f c)))
  :hints (("Goal" :in-theory (enable in-ran restrict))
          (witness x)))

(defthmz in-ran-restrict
  (equal (in y (ran-restrict f c))
         (exists x (and (in x c) (in (cons x y) f))))
  :hints (("Goal" :in-theory (disable ran-restrict)
                  :cases ((in y (ran-restrict f c))))))

(in-theory (disable ran-restrict))

(defunz pred (a x r)
  (zsub y a (in (cons y x) r)))
    
(in-theory (disable pred))
