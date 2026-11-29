; License: A 3-clause BSD license.  See the LICENSE file distributed with ACL2.

(in-package "ZF")

; Experiments with types.lisp: deftypez, defunt and zdomain.

(include-book "types")
(include-book "std/testing/must-fail" :dir :system)
(include-book "std/testing/assert-bang" :dir :system)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
;;; Set types
;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Naturals: register ACL2's natp, with carrier omega (Infinity).
(deftypez natp (x)
  :set (omega))

; Booleans: register ACL2's booleanp, with an explicit carrier.
(deftypez booleanp (x)
  :set (pair t nil))

; The same as an enumeration (the predicate and carrier are derived).
(deftypez bool (x)
  (:enum t nil))

(deftypez digit (x)
  (:enum 0 1 2 3 4 5 6 7 8 9))

; Subsets of a parameter set (Power Set).
(deftypez subset-of (x a)
  (subset x a)
  :set (powerset a))

; Elements of a parameter set.
(deftypez elem (x a)
  (:in a))

; Products, over types with and without parameters.
(deftypez nat-pair (x)
  (:prod natp natp))

(deftypez pair-of (x a b)
  (:prod (elem a) (subset-of b)))

; Union, subtype (Comprehension) and intersection.
(deftypez nat-or-bool (x)
  (:or natp bool))

(deftypez even-nat (x)
  (:sub natp (evenp x)))

(deftypez small-even (x)
  (:and even-nat digit))

; A type given by a bound: the x in omega with a quantified property.
(deftypez nat-sub-a (x a)
  (and (natp x) (forall y (implies (in y a) (in x y))))
  :bound (omega))

; A type that is a set only under a hypothesis: the x in every element of s.
; It is (inter s) when s is not empty, and every set when s is empty.
(deftypez in-all (x s)
  (forall y (implies (in y s) (in x y)))
  :set (inter s)
  :hyps ((not (equal s 0))))

(defthmz in-all-0-everything
  (in-all x 0)
  :hints (("Goal" :in-theory (enable in-all))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
;;; Classes
;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; ALL (every set) is in types.lisp, proved to be a proper class.

; Ordinals: transitive sets well-ordered by membership.  A class; that it is
; a proper class is Burali-Forti, not proved here, so its status is :class.

(defunz transitivep (x)
  (forall y (implies (in y x) (subset y x))))

(defunz in-rel (a)
  (zsub p (cartesian a a) (in (car p) (cdr p)))
  :gen-in t)

(deftypez ordinalp (x)
  (and (transitivep x)
       (well-order-on x (in-rel x))))

(acl2::must-fail
 (deftypez ordinalp2 (x)
   (and (transitivep x)
        (well-order-on x (in-rel x)))
   :is-set t))

; A recursive type: lists of naturals.  It is a set (a countable union), but
; there is no carrier for it yet (finite sequences are not defined in this
; theory), so it is registered as a class.
(deftypez nat-listp (x))

(acl2::must-fail
 (deftypez nat-listp (x) :is-set t))

; The singletons {x}: a proper class, since {s} is not in s (no 2-cycles of
; membership, by Regularity).

(defthmz no-2-cycle
  (not (and (in a b) (in b a)))
  :hints (("Goal" :use ((:instance min-in-2 (a a) (z (pair a b)))
                        (:instance min-in-2 (a b) (z (pair a b)))
                        (:instance min-in-1 (z (pair a b))))
           :in-theory (disable min-in-1 min-in-2))))

(defthmz min-in-singleton
  (equal (min-in (singleton s)) s)
  :hints (("Goal" :use ((:instance min-in-1 (z (singleton s))))
           :in-theory (disable min-in-1))))

(deftypez singletonp (x)
  (equal x (singleton (min-in x)))
  :proper-class t
  :proper-class-witness (singleton s)
  :proper-class-hints (("Goal" :in-theory (enable singletonp)
                        :use ((:instance no-2-cycle (a s) (b (singleton s)))))))

; A subtype of a class with no carrier from its parent: :sub of ALL.
(deftypez nonempty (x)
  (:sub all (not (equal x 0))))

(acl2::assert! (eq (ztype-get :status 'nonempty (w state)) :class))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
;;; Typed functions
;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defunt nat-inc ((n natp))
  (+ 1 n)
  :ret natp)

(defunt bool-not ((b bool))
  (not b)
  :ret bool
  :ret-hints (("Goal" :in-theory (enable bool))))

(defunt swap ((p nat-pair))
  (cons (cdr p) (car p))
  :ret nat-pair
  :ret-hints (("Goal" :in-theory (enable nat-pair))))

(defunt nat-plus ((m natp) (n natp))
  (+ m n)
  :ret natp)

; Dependent: the type of x mentions the earlier argument a.
(defunt pick ((a (subset-of (omega))) (x (elem a)))
  x
  :ret natp
  :ret-hints (("Goal" :in-theory (enable subset-of elem))
              (witness x)))

; Proper class domain.
(defunt app ((f all) (x all))
  (apply f x))

; Class domain, not known to be a proper class.
(defunt ord-succ ((a ordinalp))
  (insert a a))

; A domain that is a set only under a hypothesis that fails: s may be 0.
(defunt meet-elt ((s (subset-of (powerset (omega)))) (x (in-all s)))
  x)

; Guards from types: fine for executable predicates, not for quantified ones.
(defunt nat-inc-g ((n natp))
  (+ 1 n)
  :guard-types t)

(acl2::must-fail
 (defunt sub-id-g ((x (subset-of (omega))))
   x
   :guard-types t))

; A type may mention only earlier arguments.
(acl2::must-fail
 (defunt bad-order ((x (elem a)) (a all))
   x))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
;;; The hook for :gen-set
;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defun zdomain-dom (fn wrld)
  (declare (xargs :mode :program))
  (mv-let (m info)
    (zdomain fn wrld)
    (if m :error (cdr (assoc-eq :dom info)))))

(defun zdomain-msg (fn wrld)
  (declare (xargs :mode :program))
  (mv-let (m info)
    (zdomain fn wrld)
    (declare (ignore info))
    m))

(acl2::assert! (equal (zdomain-dom 'nat-inc (w state)) '(natp$carrier)))
(acl2::assert! (equal (zdomain-dom 'nat-plus (w state))
                '(cartesian (natp$carrier)
                            (cartesian (natp$carrier) (singleton nil)))))
(acl2::assert! (equal (zdomain-dom 'pick (w state))
                '(union (zimg a (subset-of$carrier (omega))
                              (zimg tl (cartesian (elem$carrier a)
                                                  (singleton nil))
                                    (cons a tl))))))
(acl2::assert! (eq (zdomain-dom 'app (w state)) :error))
(acl2::assert! (eq (zdomain-dom 'ord-succ (w state)) :error))
(acl2::assert! (equal (zdomain-dom 'nat-inc-g (w state)) '(natp$carrier)))

(show-zdomain nat-inc)
(show-zdomain swap)
(show-zdomain nat-plus)
(show-zdomain pick)
(show-zdomain meet-elt)
(acl2::must-fail (show-zdomain app))
(acl2::must-fail (show-zdomain ord-succ))
(acl2::must-fail (show-zdomain natp))

; What :gen-set would do with the answer: define the graph from :graph, by
; defunz, and use it.

(defmacro defgraph (name fn &key (key ':graph) (gen-in 't))
  `(make-event
    (mv-let (m info)
      (zdomain ',fn (w state))
      (if m
          (er soft 'defgraph "~@0" m)
        (value `(defunz ,',name () ,(cdr (assoc-eq ,key info))
                  ,@(and ,gen-in '(:gen-in t))))))))

(defgraph nat-inc$graph nat-inc)

(defthmz nat-inc$graph-example
  (in (cons 3 4) (nat-inc$graph))
  :hints (("Goal" :in-theory (enable nat-inc$graph$in))
          (witness 3)))

(defgraph nat-plus$graph nat-plus)

; The dependent domain of pick, as a set: elaborated by defunz.
(defgraph pick$dom pick :key :dom)

(defgraph pick$graph pick :gen-in nil)
