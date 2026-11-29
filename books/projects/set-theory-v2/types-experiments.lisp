; License: A 3-clause BSD license.  See the LICENSE file distributed with ACL2.

(in-package "ZF")

; Experiments with types.lisp: deftypez, register-typez, defdata-subtypez,
; definez and zdomain.

(include-book "types")
(include-book "std/testing/must-fail" :dir :system)
(include-book "std/testing/assert-bang" :dir :system)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
;;; Types that are sets, with the obligation proved automatically
;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The base types nat and boolean (types.lisp) are sets, proved with
; (witness (omega)) and (witness (pair t nil)).

(deftypez digit (enum '(0 1 2 3 4 5 6 7 8 9))
  :is-set t)

(deftypez color (oneof 'red 'green 'blue)
  :is-set t)

(deftypez nat-pair (cons nat nat)
  :is-set t)

(deftypez nat-or-bool (oneof nat boolean)
  :is-set t)

; Comprehension, through :satisfies.
(deftypez even-nat nat
  :satisfies (evenp x)
  :is-set t)

; Parameters (not in defdata).
(deftypez (elem a) (elementof a)
  :is-set t)

; Power set; the predicate has a quantifier.
(deftypez (subset-of a) (subsetof (elem a))
  :is-set t)

(deftypez (pair-of a b) (cons (elem a) (subset-of b))
  :is-set t)

; What is generated, for nat-pair:
;   nat-pairp                   the predicate
;   nat-pair$is-set             (exists s (forall x (equal (in x s) (nat-pairp x))))
;   nat-pair$type               its Skolem witness: the set
;   nat-pair$is-set-holds       the obligation, proved
;   nat-pair$type-in            (equal (in x (nat-pair$type)) (nat-pairp x))

(acl2::assert! (equal (ztype-get :type-fn 'nat-pair (w state))
                      'nat-pair$type))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
;;; Types that are sets, with the obligation proved by the user
;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The witness is another type's set.
(deftypez small-nat nat
  :satisfies (< x 10)
  :is-set t
  :hints ((witness (digit$type))
          ("Goal" :in-theory (enable small-natp digitp))))

; A set only under a hypothesis: the x in every element of s is the
; intersection of s when s is not empty (and every set when s is empty).
(defunz in-allp (x s)
  (forall y (implies (in y s) (in x y))))

(defthmz in-inter-is-in-all
  (implies (not (equal s 0))
           (equal (in x (inter s)) (in-allp x s)))
  :hints ((quant-rewrite)))

(register-typez in-all :predicate in-allp :params (s)
  :is-set t
  :hyps ((not (equal s 0)))
  :hints ((witness (inter s))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
;;; Types not proved to be sets
;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Lists, recursive types (nat-list would clash with ACL2's nat-listp; defdata
; then proves that the existing predicate is the same).  Lists of naturals are a set (a countable union),
; but there are no finite sequences in this theory yet to prove it.
(deftypez nlist (listof nat))

(deftypez tree (oneof 'leaf (cons tree tree)))

(acl2::must-fail
 (deftypez nlist2 (listof nat) :is-set t))

; Ordinals: a class (a proper class, by Burali-Forti, not proved).
(defunz transitivep (x)
  (forall y (implies (in y x) (subset y x))))

(defunz in-rel (a)
  (zsub p (cartesian a a) (in (car p) (cdr p)))
  :gen-in t)

(defunz ordinalp (x)
  (and (transitivep x)
       (well-order-on x (in-rel x))))

(register-typez ordinal :predicate ordinalp)

(acl2::must-fail
 (register-typez ordinal2 :predicate ordinalp :is-set t))

; A subtype of a class: no automatic proof.
(deftypez nonempty all :satisfies (not (equal x 0)))

(acl2::must-fail
 (deftypez nonempty2 all :satisfies (not (equal x 0)) :is-set t))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
;;; Subtypes and disjointness
;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defdata-subtypez digit nat)

(defdata-subtypez even-nat nat)

(defdata-disjointz color nat)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
;;; Typed definitions
;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; As definec.  The guard is the input contract when its predicates are guard
; verified.
(definez nat-inc (n :nat) :nat
  (+ 1 n))

(acl2::assert! (equal (acl2::guard 'nat-inc nil (w state)) '(natp n)))

(definez bool-not (b :bool) :bool
  (not b))

(definez swap (p :nat-pair) :nat-pair
  (cons (cdr p) (car p)))

(definez nat-plus (m :nat n :nat) :nat
  (+ m n))

; Recursive: the contract is proved by induction on the function.
(definez nlist-len (l :nlist) :nat
  (if (consp l) (+ 1 (nlist-len (cdr l))) 0))

; Several types for an argument (as definec).
(definez digit-inc (d :digit :nat) :nat
  (+ 1 d))

; A type with a quantified predicate: no guard.
(definez pick (a (subset-of (omega)) x (elem a)) :nat
  x
  :function-contract-hints (("Goal" :in-theory (enable elemp))
                            (witness x)))

(acl2::assert! (equal (acl2::guard 'pick nil (w state)) acl2::*t*))

; Types that are not sets.
(definez app (f :all x :all) :all
  (apply f x))

(definez ord-succ (a :ordinal) :all
  (insert a a))

; A set only under a hypothesis that may fail: s may be 0.
(definez meet-elt (s (subset-of (powerset (omega))) x (in-all s)) :all
  x)

; :params, for zify: x comes first, and its type mentions a.
(definez elem-succ (x (elem a) a (subset-of (omega))) :nat
  (+ 1 x)
  :params (a)
  :function-contract-hints (("Goal" :in-theory (enable elemp))
                            (witness x)))

(acl2::must-fail
 (definez elem-succ2 (x (elem a) a (subset-of (omega))) :nat
   (+ 1 x)))

(acl2::must-fail
 (definez bad-type (x :no-such-type) :nat x))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
;;; The hook for :gen-set
;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defun zdomain-dom (fn wrld)
  (declare (xargs :mode :program))
  (mv-let (m info)
    (zdomain fn wrld)
    (if m :error (cdr (assoc-eq :dom info)))))

(acl2::assert! (equal (zdomain-dom 'nat-inc (w state)) '(nat$type)))
(acl2::assert! (equal (zdomain-dom 'nat-plus (w state))
                      '(cartesian (nat$type)
                                  (cartesian (nat$type) (singleton nil)))))
(acl2::assert! (equal (zdomain-dom 'pick (w state))
                      '(union (zimg a (subset-of$type (omega))
                                    (zimg tl (cartesian (elem$type a)
                                                        (singleton nil))
                                          (cons a tl))))))
(acl2::assert! (equal (zdomain-dom 'elem-succ (w state)) '(elem$type a)))
(acl2::assert! (eq (zdomain-dom 'app (w state)) :error))
(acl2::assert! (eq (zdomain-dom 'ord-succ (w state)) :error))
(acl2::assert! (eq (zdomain-dom 'nlist-len (w state)) :error))
(acl2::assert! (eq (zdomain-dom 'digit-inc (w state)) :error))

(show-zdomain nat-inc)
(show-zdomain swap)
(show-zdomain nat-plus)
(show-zdomain nat-plus :params (m))
(show-zdomain pick)
(show-zdomain meet-elt)
(show-zdomain elem-succ)

; What :gen-set would do with the answer: define the graph from :graph.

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

(defgraph pick$dom pick :key :dom)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
;;; The table guards reject unjustified entries
;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; A set without its theorem.
(acl2::must-fail
 (table ztype-table 'nlist2
        '((:predicate . nlistp) (:formals x) (:is-set . t)
          (:type-fn . nlist2$type) (:hyps) (:props))))

; Right names, wrong formula.
(defun ordinal3$type () 0)

(defthmz ordinal3$type-in
  (implies (equal x 0) (equal (in x (ordinal3$type)) nil)))

(acl2::must-fail
 (table ztype-table 'ordinal3
        '((:predicate . ordinalp) (:formals x) (:is-set . t)
          (:type-fn . ordinal3$type) (:hyps) (:props))))

; Dropping the hypotheses of a conditional set.
(acl2::must-fail
 (table ztype-table 'in-all2
        '((:predicate . in-allp) (:formals x s) (:is-set . t)
          (:type-fn . in-all$type) (:hyps) (:props))))

; A contract that was not proved, or for other types.
(acl2::must-fail
 (table zsig-table 'app
        '((:formals f x) (:types (all) (all)) (:params) (:ret . nat)
          (:contract . app-contract))))

(acl2::must-fail
 (table zsig-table 'nat-inc
        '((:formals n) (:types (bool)) (:params) (:ret . nat)
          (:contract . nat-inc-contract))))
