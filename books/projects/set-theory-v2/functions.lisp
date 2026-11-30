; License: A 3-clause BSD license.  See the LICENSE file distributed with ACL2.

(in-package "ZF")

(include-book "relations")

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
                  :in-theory (enable dom$in))
          (witness y)))

(in-theory (disable apply))

(defthmdz in-funp
  (implies (funp f)
           (equal (in p f)
                  (and (consp p)
                       (in (car p) (dom f))
                       (equal (cdr p) (apply f (car p))))))
  :hints ((skolemize) ("Goal" :in-theory (enable dom$in))
          (witness (:tuple (car p)
                           (cdr p)
                           (apply f (car p)))
                   (cdr p))))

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

(in-theory (disable injective))

(defun bijective (f a b)
  (and (injective f)
       (equal (dom f) a)
       (equal (ran f) b)))

(defthmz bijective-inverse
  (implies (bijective f a b)
           (bijective (inverse f) b a)))

(in-theory (disable bijective))
