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
  :hints (("Goal" :in-theory (enable dom$in))
          (witness (:tuple (car p)
                           (cdr p)
                           (apply f (car p)))
                   p
                   (cdr p))))

(in-theory (disable funp maps))

(defun injectivep (f)
  (and (funp f) (funp (inverse f))))

(in-theory (disable injectivep))

(defun bijectivep (f a b)
  (and (injectivep f)
       (equal (dom f) a)
       (equal (ran f) b)))

(in-theory (disable bijectivep))
