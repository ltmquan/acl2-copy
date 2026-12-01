; License: A 3-clause BSD license.  See the LICENSE file distributed with ACL2.

(in-package "ZF")

(include-book "relations")

(set-quant-mode t)

(defunz funp (f)
  (and (relationp f)
       (forall (x y z)
         (implies (and (in (cons x y) f)
                       (in (cons x z) f))
                  (equal y z)))))

(defun maps (f a b) ; f: A -> B
  (and (funp f)
       (equal (dom f) a)
       (subset (ran f) b)))

(defchoose apply-choice (y) (f x)
  (in (cons x y) f))

(defun apply (f x)
  (if (in x (dom f))
      (apply-choice f x)
    0))

(defthmz apply-rewrite
  (implies (in (cons x y) f)
           (in (cons x (apply f x)) f))
  :hints (("Goal" :use apply-choice
                  :in-theory (enable dom$in))))

(in-theory (disable apply))

(defthmdz in-funp
  (implies (funp f)
           (equal (in p f)
                  (and (consp p)
                       (in (car p) (dom f))
                       (equal (cdr p) (apply f (car p))))))
  :hints (("Goal" :in-theory (enable dom$in))
          (skolemize)
          (witness p.ap3 p)
          (witness x.mnq (:tuple (car p)
                                 (cdr p)
                                 (apply f (car p))))
          (witness p-b.7ey (cdr p))))

(in-theory (disable funp maps))

(defthmz in-cons-apply
  (implies (and (funp f) (in x (dom f)))
           (in (cons x (apply f x)) f))
  :hints (("Goal" :in-theory (enable in-funp))))

(defthmz in-apply-ran
  (implies (and (funp f) (in x (dom f)))
           (in (apply f x) (ran f)))
  :hints (("Goal" :use in-cons-apply
                  :in-theory (disable in-cons-apply))))

(defun injective (f)
  (and (funp f) (funp (inverse f))))

(defthmz injective-inverse
  (implies (injective f)
           (injective (inverse f)))
  :hints (("Goal" :in-theory (enable funp))))

(defthmz apply-inverse-in-dom
  (implies (and (injective f) (in y (ran f)))
           (in (apply (inverse f) y) (dom f)))
  :hints (("Goal" :use (:instance in-apply-ran
                                  (f (inverse f))
                                  (x y)))))

(defthmz apply-apply-inverse
  (implies (and (injective f) (in y (ran f)))
           (equal (apply f (apply (inverse f) y)) y))
  :hints (("Goal" :use ((:instance in-cons-apply
                                   (f (inverse f))
                                   (x y))
                        (:instance in-funp
                                   (p (cons (apply (inverse f) y) y))))
                  :in-theory (disable in-cons-apply))))

(in-theory (disable injective))

(defun bijective (f a b)
  (and (injective f)
       (equal (dom f) a)
       (equal (ran f) b)))

(defthmz bijective-implies-funp
  (implies (bijective f a b)
           (funp f))
  :hints (("Goal" :in-theory (enable injective)))
  :rule-classes :forward-chaining)

(defthmz bijective-inverse
  (implies (bijective f a b)
           (bijective (inverse f) b a)))

(defthmz bijective-implies-in-apply
  (implies (and (bijective f a b) (in x a))
           (in (apply f x) b))
  :hints (("Goal" :in-theory (enable injective))))

(defthmz bijective-implies-in-dom
  (implies (and (bijective f a b) (in x a))
           (in x (dom f))))

(in-theory (disable bijective))
