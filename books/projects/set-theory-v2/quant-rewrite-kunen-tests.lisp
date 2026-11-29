; License: A 3-clause BSD license.  See the LICENSE file distributed with ACL2.

; A stress test of quant-rewrite.lisp on the definitions of base.lisp
; (Relation & Function): natural lemmas, each with the fewest hints that
; prove it.  The membership rules of base.lisp (in-dom, in-inverse, ...) are
; disabled, so that the rewriting is the hint's.
;
; Summary (times are those of the hints given, in seconds, on one machine):
;
;   no hints:            in-pred, pred-subset, in-restrict, relationp-restrict,
;                        leastp-in                                     (0.00)
;   (quant-rewrite-laws): in-dom-restrict (0.11), in-ran-restrict (0.05),
;                        dom-inverse (0.11)
;   coi's hints only (instantiating foralls of the hypotheses; the laws do
;   not help):           funp-restrict (0.2), transitive-on-subset (0.8),
;                        trichotomy-on-subset (0.4), irreflexive-on-subset
;                        (0.3), total-order-on-subset (1.7),
;                        well-order-on-subset (2.1), asymmetric (0.3),
;                        leastp-unique (1.2)
;   the laws, coi's hints and with-quant-functions (a function for the
;   rewritten forall of (funp (inverse f))):
;                        injectivep-restrict (1.0)
;   not proved:          isomorphic-reflexive (a witness, the identity
;                        relation, and a lemma about apply), inverse-order-
;                        preserving (reasoning about apply and inverse).

(in-package "ZF")

(include-book "orders")
(include-book "std/testing/must-fail" :dir :system)

(in-theory (disable in-dom in-ran in-dom-implies-in-cons in-cons-implies-in-dom
                    in-ran-implies-in-cons in-cons-implies-in-ran
                    in-cartesian in-union2 in-inter in-inter2 in-inverse))

; The theory books disable each function after its theory; these tests were
; written with the non-quantifier ones enabled, so that the hint sees inside
; them.
(in-theory (enable union2 inter inter2 diff cartesian dom ran inverse funp maps
                   restrict ran-restrict injectivep bijectivep total-order-on
                   leastp well-order-on pred))

;;; No hints: comprehension, and trivial quantifier steps.

(defthmz in-pred
  (equal (in y (pred a x r))
         (and (in y a) (in (cons y x) r))))

(defthmz pred-subset
  (subset (pred a x r) a))

(defthmz in-restrict
  (equal (in p (restrict f c))
         (and (in p f) (consp p) (in (car p) c))))

(defthmz relationp-restrict
  (relationp (restrict f c)))

(defthmz leastp-in
  (implies (leastp x b r)
           (in x b)))

;;; The laws: rewriting inside the exists of dom and ran, with pair splitting,
;;; the one-point rule and miniscoping.

(defthmz in-dom-restrict
  (equal (in x (dom (restrict f c)))
         (and (in x c) (in x (dom f))))
  :hints ((quant-rewrite-laws)))

(defthmz in-ran-restrict
  (equal (in y (ran-restrict f c))
         (exists x (and (in x c) (in (cons x y) f))))
  :hints ((quant-rewrite-laws)))

(defthmz dom-inverse
  (equal (in x (dom (inverse r)))
         (in x (ran r)))
  :hints ((quant-rewrite-laws)))

;;; Coi's hints: these need foralls of the hypotheses instantiated (with the
;;; Skolem witness of the conclusion), which is not rewriting.

(defthmz funp-restrict
  (implies (funp f)
           (funp (restrict f c)))
  :hints ((quant::skosimp) (quant::inst?)))

(defthmz transitive-on-subset
  (implies (and (transitive-on a r) (subset b a))
           (transitive-on b r))
  :hints ((quant::skosimp) (quant::inst?)))

(defthmz trichotomy-on-subset
  (implies (and (trichotomy-on a r) (subset b a))
           (trichotomy-on b r))
  :hints ((quant::skosimp) (quant::inst?)))

(defthmz irreflexive-on-subset
  (implies (and (irreflexive-on a r) (subset b a))
           (irreflexive-on b r))
  :hints ((quant::skosimp) (quant::inst?)))

(defthmz total-order-on-subset
  (implies (and (total-order-on a r) (subset b a))
           (total-order-on b r))
  :hints ((quant::skosimp) (quant::inst?)))

(defthmz well-order-on-subset
  (implies (and (well-order-on a r) (subset b a))
           (well-order-on b r))
  :hints ((quant::skosimp) (quant::inst?)))

(defthmz asymmetric
  (implies (and (transitive-on a r) (irreflexive-on a r)
                (in x a) (in y a) (in (cons x y) r))
           (not (in (cons y x) r)))
  :hints ((quant::skosimp) (quant::inst?))
  ; As a rewrite rule it makes coi's instantiation in leastp-unique loop.
  :rule-classes nil)

(defthmz leastp-unique
  (implies (and (total-order-on a r) (subset b a)
                (leastp x b r) (leastp y b r))
           (equal x y))
  :hints ((quant::skosimp) (quant::inst?))
  :rule-classes nil)

;;; Both: (funp (inverse f)) has the forall
;;;   (forall (x y z) (implies (and (in (cons x y) (inverse f))
;;;                                 (in (cons x z) (inverse f)))
;;;                            (equal y z))),
;;; which the laws rewrite to
;;;   (forall (x y z) (implies (and (in (cons y x) f) (in (cons z x) f))
;;;                            (equal y z)))
;;; (the exists of inverse, after pair splitting, gives (equal x (cons b a))
;;; and the one-point rule a := (cdr x), b := (car x)).  That forall has no
;;; function; with-quant-functions defines it, and coi's hints instantiate it.

(with-quant-functions
 (defthmz injectivep-restrict
   (implies (injectivep f)
            (injectivep (restrict f c)))
   :hints ((quant-rewrite-laws) (quant::skosimp) (quant::inst?))))

;;; Not proved.

; The identity relation on a is the witness, which needs a function first;
; with it, the bijection parts are proved but order-preserving is left with
; (apply-choice (id-on a) x), which needs a lemma about apply on a function
; (that (apply f x) is the y with (in (cons x y) f)).  Checkpoint:
;   (implies (and ... (not (equal (in (cons (car h35) (car h32)) r)
;                                 (in (cons (apply-choice (id-on a) (car h35))
;                                           (apply-choice (id-on a) (car h32)))
;                                     r)))
;                 ...)
;            (isomorphic a r a r))
(defunz id-on (a)
  (zimg x a (cons x x)))

(acl2::must-fail
 (defthmz isomorphic-reflexive
   (isomorphic a r a r)
   :hints ((witness (id-on a)) (quant-rewrite-laws)
           (quant::skosimp) (quant::inst?))))

; Also about apply (of f and of (inverse f)): the checkpoint has the Skolem
; witnesses of order-preserving and the hypotheses of bijective, with apply
; of the inverse not related to apply of f.
(acl2::must-fail
 (defthmz inverse-order-preserving
   (implies (and (bijective f a b)
                 (order-preserving f a r s))
            (order-preserving (inverse f) b s r))
   :hints ((quant-rewrite-laws) (quant::skosimp) (quant::inst?))))
