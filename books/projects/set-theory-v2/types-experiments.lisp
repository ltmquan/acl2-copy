; License: A 3-clause BSD license.  See the LICENSE file distributed with ACL2.

(in-package "ZF")

; Experiments with types.lisp: deftypez, definez and zdomain.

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

(definez nat-inc ((n natp))
  (+ 1 n)
  :ret natp)

(definez bool-not ((b bool))
  (not b)
  :ret bool
  :ret-hints (("Goal" :in-theory (enable bool))))

(definez swap ((p nat-pair))
  (cons (cdr p) (car p))
  :ret nat-pair
  :ret-hints (("Goal" :in-theory (enable nat-pair))))

(definez nat-plus ((m natp) (n natp))
  (+ m n)
  :ret natp)

; Dependent: the type of x mentions the earlier argument a.
(definez pick ((a (subset-of (omega))) (x (elem a)))
  x
  :ret natp
  :ret-hints (("Goal" :in-theory (enable subset-of elem))
              (witness x)))

; Proper class domain.
(definez app ((f all) (x all))
  (apply f x))

; Class domain, not known to be a proper class.
(definez ord-succ ((a ordinalp))
  (insert a a))

; A domain that is a set only under a hypothesis that fails: s may be 0.
(definez meet-elt ((s (subset-of (powerset (omega)))) (x (in-all s)))
  x)

; Guards from types: fine for executable predicates, not for quantified ones.
(definez nat-inc-g ((n natp))
  (+ 1 n)
  :guard-types t)

(acl2::must-fail
 (definez sub-id-g ((x (subset-of (omega))))
   x
   :guard-types t))

; A type may mention only earlier arguments.
(acl2::must-fail
 (definez bad-order ((x (elem a)) (a all))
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

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
;;; Parameters, for zify
;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Zify's graph is (zimg x dom (cons x (fn x params))): x comes first, and dom
; may mention the params, so x's type mentions a later formal.  :params allows
; that; the domain is then over x alone.

(definez elem-succ ((x (elem a)) (a (subset-of (omega))))
  (+ 1 x)
  :params (a))

(acl2::assert! (equal (zdomain-dom 'elem-succ (w state)) '(elem$carrier a)))

(show-zdomain elem-succ)

; Holding a formal fixed by hand: the domain of nat-plus over n, for fixed m.
(show-zdomain nat-plus :params (m))

; Without :params the type of x may not mention a.
(acl2::must-fail
 (definez elem-succ2 ((x (elem a)) (a (subset-of (omega))))
   (+ 1 x)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
;;; The table guards reject unjustified entries
;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; No carrier function.
(acl2::must-fail
 (table ztype-table 'ordinalp
        '((:formals x) (:carrier . ordinalp$carrier) (:hyps) (:status . :set)
          (:parent) (:thm . ordinalp$carrier-in) (:props))))

; A carrier and a theorem with the right names, but the wrong formula.
(defunz nat-listp$carrier () 0)

(defthmz nat-listp$carrier-in
  (implies (equal x 0)
           (equal (in x (nat-listp$carrier)) nil)))

(acl2::must-fail
 (table ztype-table 'nat-listp
        '((:formals x) (:carrier . nat-listp$carrier) (:hyps) (:status . :set)
          (:parent) (:thm . nat-listp$carrier-in) (:props))))

; Proper class without a proof.
(acl2::must-fail
 (table ztype-table 'ordinalp
        '((:formals x) (:carrier) (:hyps) (:status . :proper-class)
          (:parent) (:thm . ordinalp$proper-class) (:props))))

; Proper class with another type's proof.
(acl2::must-fail
 (table ztype-table 'ordinalp
        '((:formals x) (:carrier) (:hyps) (:status . :proper-class)
          (:parent) (:thm . all$proper-class) (:props))))

; A set type with its hypotheses dropped.
(acl2::must-fail
 (table ztype-table 'in-all
        '((:formals x s) (:carrier . in-all$carrier) (:hyps) (:status . :set)
          (:parent) (:thm . in-all$carrier-in) (:props inter$set$prop zfc))))

; Weakening an entry is fine: in-all as a class.
(table ztype-table 'in-all
       '((:formals x s) (:carrier) (:hyps) (:status . :class)
         (:parent) (:thm) (:props)))

; A signature with a return type that was not proved.
(acl2::must-fail
 (table zsig-table 'app
        '((:formals f x) (:types all all) (:params) (:ret . natp))))

; A signature with other argument types than the contract's.
(acl2::must-fail
 (table zsig-table 'nat-inc
        '((:formals n) (:types bool) (:params) (:ret . natp))))

; Wrong formals.
(acl2::must-fail
 (table zsig-table 'nat-inc
        '((:formals m) (:types natp) (:params) (:ret . natp))))
