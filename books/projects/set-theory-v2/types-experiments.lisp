; License: A 3-clause BSD license.  See the LICENSE file distributed with ACL2.

(in-package "ZF")

; Experiments with types.lisp: deftypez, register-typez, deftypez-subtype,
; deftypez-disjoint, definez and zdomain.

(include-book "types")
(include-book "std/testing/must-fail" :dir :system)
(include-book "std/testing/assert-bang" :dir :system)

; The disables of types.lisp are local there (the generated proofs disable
; the same runes in their hints); the graphs below need them too.
(local (in-theory (disable singleton (:e singleton) insert (:e insert)
                           (:e union2))))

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

; The ZF combinators.  Subsetof: the predicate has a quantifier, the set is a
; power set.
(deftypez nat-set (subsetof nat)
  :is-set t)

(deftypez digit-set (subsetof digit)
  :is-set t)

; Elementof: the elements of a given set.
(deftypez digit-elt (elementof (digit$type))
  :is-set t)

(deftypez nat-set-pair (cons nat-set nat-set)
  :is-set t)

; What is generated, for nat-pair:
;   nat-pairp                   the predicate
;   nat-pair$is-set             (exists s (forall x (equal (in x s) (nat-pairp x))))
;   nat-pair$type               its Skolem witness: the set
;   nat-pair$witness-in         (equal (in x (cartesian (nat$type) (nat$type)))
;                                      (nat-pairp x)), for the automatic proof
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

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
;;; Types not proved to be sets
;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Lists, recursive types (nat-list would clash with ACL2's nat-listp; defdata
; then proves that the existing predicate is the same).  Lists of naturals are
; a set (a countable union), but there are no finite sequences in this theory
; yet to prove it.
(deftypez nlist (listof nat))

(deftypez tree (oneof 'leaf (cons tree tree)))

; :satisfies on a recursive type applies to the whole value, not to every
; tail: the recursion is on an auxiliary predicate, len3$corep.
(deftypez len3 (listof nat) :satisfies (equal (len x) 3))

(acl2::assert! (len3p '(1 2 3)))
(acl2::assert! (not (len3p '(1 2))))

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

; No parameters, and elementof takes a set without variables.
(acl2::must-fail
 (deftypez (elem a) (elementof a)))

(acl2::must-fail
 (deftypez elem2 (elementof a)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
;;; Subtypes and disjointness
;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(deftypez-subtype digit nat)

(deftypez-subtype even-nat nat)

(deftypez-disjoint color nat)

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
(definez nat-set-insert (n :nat s :nat-set) :nat-set
  (insert n s)
  :function-contract-hints ((quant::inst?)))

(acl2::assert! (equal (acl2::guard 'nat-set-insert nil (w state)) acl2::*t*))

; Types that are not sets.
(definez app (f :all x :all) :all
  (apply f x))

(definez ord-succ (a :ordinal) :all
  (insert a a))

; A skipped function contract is not recorded in the signature.
(definez nat-dec (n :nat) :nat
  (if (zp n) 0 (- n 1))
  :skip-function-contractp t)

(acl2::assert! (null (cdr (assoc-eq :contract
                                    (cdr (assoc-eq 'nat-dec
                                                   (table-alist 'zsig-table
                                                                (w state))))))))

; Body contracts, as definec: the guards must be verified.
(acl2::must-fail
 (definez nat-car (n :nat) :nat
   (car n)))

(definez nat-car2 (n :nat) :all
  (car n)
  :skip-body-contractsp t)

; Types are type names only (keywords), as in definec.
(acl2::must-fail
 (definez bad-type (x :no-such-type) :nat x))

(acl2::must-fail
 (definez bad-type2 (x (subsetof nat)) :nat x))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
;;; :gen-set: graphs by zify and zify*
;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defun zdomain-zify (fn wrld)
  (declare (xargs :mode :program))
  (mv-let (m info)
    (zdomain fn wrld)
    (if m :error (cdr (assoc-eq :zify info)))))

(acl2::assert! (equal (zdomain-zify 'nat-inc (w state))
                      '(zify nat-inc$graph nat-inc
                             :dom (nat$type) :ran (nat$type))))
(acl2::assert! (equal (zdomain-zify 'nat-plus (w state))
                      '(zify* nat-plus$graph nat-plus 2
                              :dom (prodn (nat$type) (nat$type))
                              :ran (nat$type))))
(acl2::assert! (eq (zdomain-zify 'app (w state)) :error))
(acl2::assert! (eq (zdomain-zify 'ord-succ (w state)) :error))
(acl2::assert! (eq (zdomain-zify 'nlist-len (w state)) :error))
(acl2::assert! (eq (zdomain-zify 'digit-inc (w state)) :error))

; One argument: zify.  :gen-set t on definez.
(definez nat-double (n :nat) :nat
  (* 2 n)
  :gen-set t)

(defthmz nat-double$graph-example
  (equal (apply (nat-double$graph) 3) 6))

(defthmz nat-double$graph-apply
  (implies (natp n)
           (equal (apply (nat-double$graph) n) (nat-double n))))

; The graph of a function defined earlier, from its signature.
(definez-gen-set nat-inc nil)

; A set type with props (nat-pair's set is a cartesian).
(definez-gen-set swap nil)

; The props of nat-pair$type-in (its set is a cartesian) are needed here, and
; defthmz does not find them from the formula.
(defthmz swap$graph-apply
  (implies (nat-pairp p)
           (equal (apply (swap$graph) p) (swap p)))
  :props (zfc zi$1$prop zi$2$prop))

; Several arguments: zify*, on argument lists.
(definez nat-times (m :nat n :nat) :nat
  (* m n)
  :gen-set t)

(defthmz nat-times$graph-apply
  (implies (and (natp m) (natp n))
           (equal (apply (nat-times$graph) (list m n))
                  (nat-times m n))))

(defthmz nat-times$graph-example
  (equal (apply (nat-times$graph) (list 3 4)) 12))

; A set argument and a set result: (prodn (nat$type) (nat-set$type)).
(definez-gen-set nat-set-insert nil)

; A result type that is not a set: no :ran.
(definez digit-to-nlist (d :digit) :nlist
  (list d)
  :gen-set t)

; Refused: an argument type that is not a set.
(acl2::must-fail
 (definez app2 (f :all x :all) :all
   (apply f x)
   :gen-set t))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
;;; The table guards reject unjustified entries
;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; A set without its theorem.
(acl2::must-fail
 (table ztype-table 'nlist2
        '((:predicate . nlistp) (:is-set . t) (:type-fn . nlist2$type)
          (:props))))

; Right names, wrong formula.
(defun ordinal3$type () 0)

(defthmz ordinal3$type-in
  (implies (equal x 0) (equal (in x (ordinal3$type)) nil)))

(acl2::must-fail
 (table ztype-table 'ordinal3
        '((:predicate . ordinalp) (:is-set . t) (:type-fn . ordinal3$type)
          (:props))))

; A contract that was not proved, or for other types.
(acl2::must-fail
 (table zsig-table 'app
        '((:formals f x) (:types (all) (all)) (:ret . nat)
          (:contract . app-contract))))

(acl2::must-fail
 (table zsig-table 'nat-inc
        '((:formals n) (:types (bool)) (:ret . nat)
          (:contract . nat-inc-contract))))

; Weakening is fine: nat-inc with result type all.
(table zsig-table 'nat-inc
       '((:formals n) (:types (nat)) (:ret . all) (:contract)))
