; License: A 3-clause BSD license.  See the LICENSE file distributed with ACL2.

; Tests of quant-rewrite.lisp: rewriting inside quantifiers and set-builders.

(in-package "ZF")

(include-book "orders")
(include-book "std/testing/must-fail" :dir :system)

; The hint records what it does in the state global zqr-log (the kind of
; each replacement and the laws used), and the formulas with no function in
; zqr-missing.  Some tests check them.  (The checks are skipped when the
; book is included, as proofs are.)

(defmacro clear-quant-rewrite-globals ()
  `(make-event (er-progn (assign zqr-log nil)
                         (assign zqr-missing nil)
                         (assign zqr-missing-props nil)
                         (value '(value-triple :cleared)))))

(defmacro logged (entry)
  `(assert-event (member-equal ',entry (@ zqr-log))))

(defun some-laws-used (law log)
  (and (consp log)
       (or (and (eq (car (car log)) :quant)
                (member-eq law (cadr (car log))))
           (some-laws-used law (cdr log)))))

; Base.lisp proves some of the theorems below (in-dom, in-cartesian, ...) by
; other means.  They are disabled here, so that the tests use the hint.
(in-theory (disable in-dom in-ran in-dom-implies-in-cons in-cons-implies-in-dom
                    in-ran-implies-in-cons in-cons-implies-in-ran
                    in-cartesian in-union2 in-inter in-inter2 in-inverse))

; The theory books disable each function after its theory; these tests were
; written with the non-quantifier ones enabled, so that the hint sees inside
; them.
(in-theory (enable union2 inter inter2 diff cartesian dom ran inverse funp maps
                   restrict ran-restrict injectivep bijectivep total-order-on
                   leastp well-order-on pred))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
;;; Tests
;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;;; Pointwise: both sides are the same after rewriting the bodies.

; The zsub inside the exists is rewritten by its comprehension rule.  The left
; quantifier is dom's (dom$exists, matched with (zsub q r (consp q)) for its
; argument); the right one gets a function by elaboration, and the rewritten
; left body matches it.
(thmz (equal (exists p (and (in p (zsub q r (consp q)))
                            (equal x (car p))))
             (exists p (and (in p r) (consp p) (equal x (car p)))))
      :hints ((quant-rewrite :laws nil)))

; The same for forall.  The rewriter returns the body as nested ifs, which
; matches the implies of the right side after normalization.
(thmz (equal (forall p (implies (in p (zsub q r (consp q)))
                                (in (car p) a)))
             (forall p (implies (and (in p r) (consp p))
                                (in (car p) a))))
      :hints ((quant-rewrite :laws nil)))

; Two bound variables.
(thmz (equal (exists (p u) (and (in p (zsub q r (consp q))) (in u p)))
             (exists (p u) (and (in p r) (consp p) (in u p))))
      :hints ((quant-rewrite :laws nil)))

; The body no longer mentions the bound variable after rewriting.
(thmz (equal (exists y (and (in a b) (equal (car (cons a y)) a)))
             (in a b))
      :hints ((quant-rewrite :laws nil)))

; Two calls whose bodies rewrite to the same formula, which has no function:
; one call becomes the other.
(clear-quant-rewrite-globals)

(thmz (equal (exists p (and (in p (zsub q r (consp q))) (in (car p) a)))
             (exists p (and (in p (zsub q r (consp q)))
                            (in p (zsub q r (consp q)))
                            (in (car p) a))))
      :hints ((quant-rewrite :laws nil)))

(logged (:quant (:cross)))

;;; In-dom

; Pointwise only: the exists of dom is rewritten to
;   (exists p (and (in p r) (consp p) (equal x (car p)))),
; whose function exists (from the first test above), giving the checkpoint
;   (equal (exists p1 (and (in p1 r) (consp p1) (equal x (car p1))))
;          (exists y1 (in (cons x y1) r))),
; which the rewriter alone does not prove (the laws do, see in-dom-by-laws).
(clear-quant-rewrite-globals)

(acl2::must-fail
 (defthmz in-dom-pointwise
   (equal (in x (dom r))
          (exists y (in (cons x y) r)))
   :hints ((quant-rewrite :laws nil))))

(assert-event (and (equal (@ zqr-log) '((:quant nil)))
                   (null (@ zqr-missing))))

; The same for ran: its rewritten exists,
;   (exists p (and (in p r) (consp p) (equal y (cdr p)))),
; has no function yet, so the hint reports it (with a defquants event to
; define it), replaces nothing, and the proof fails.
(clear-quant-rewrite-globals)

(acl2::must-fail
 (defthmz in-ran-pointwise
   (equal (in y (ran r))
          (exists x (in (cons x y) r)))
   :hints ((quant-rewrite :laws nil))))

(assert-event (and (null (@ zqr-log))
                   (equal (len (@ zqr-missing)) 1)
                   (eq (car (car (@ zqr-missing))) 'exists)))

; With-quant-functions runs the pre-pass: the formula reported by the first
; attempt gets a function (zq$n), and then the event is run.  Here the
; rewritten goal, an equality of booleans, is split into two implications,
; which coi's hints prove.

(defthmd equal-booleans-as-implies
  (implies (and (booleanp a) (booleanp b))
           (equal (equal a b)
                  (and (implies a b) (implies b a)))))

(with-quant-functions
 (defthmz in-ran-pointwise
   (equal (in y (ran r))
          (exists x (in (cons x y) r)))
   :hints ((quant-rewrite :laws nil)
           (and stable-under-simplificationp
                '(:in-theory (enable equal-booleans-as-implies)))
           (quant::skosimp)
           (quant::inst?))))

; With the laws: pair splitting (p := (cons a b), from (consp p)) and then the
; one-point rule (a := x, from (equal x a)) turn the exists of dom into
; (exists y (in (cons x y) r)), and the theorem is proved outright.
(defthmz in-dom-by-laws
  (equal (in x (dom r))
         (exists y (in (cons x y) r)))
  :hints ((quant-rewrite)))

; The same for ran, with the one-point rule on the second component.
(defthmz in-ran-by-laws
  (equal (in y (ran r))
         (exists x (in (cons x y) r)))
  :hints ((quant-rewrite)))

;;; The one-point rule for forall.
(thmz (equal (forall y (implies (and (in y b) (equal y (car x)))
                                (in y c)))
             (implies (in (car x) b) (in (car x) c)))
      :hints ((quant-rewrite)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
;;; Nested quantifiers
;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Forall over exists: the inner exists has the outer bound variable x among
; its arguments.  It is rewritten (zsub comprehension) and replaced inside the
; body of the forall, and the forall then matches the right side.  The
; justification goal of the forall has the inner exists at the witness of the
; forall, where the hint rewrites and justifies it in turn.
(thmz (equal (forall x (implies (in x a)
                                (exists p (and (in p (zsub q r (consp q)))
                                               (equal x (car p))))))
             (forall x (implies (in x a)
                                (exists p (and (in p r) (consp p)
                                               (equal x (car p)))))))
      :hints ((quant-rewrite :laws nil)))

; Exists over forall.
(thmz (equal (exists x (and (in x a)
                            (forall p (implies (in p (zsub q r (consp q)))
                                               (in (car p) x)))))
             (exists x (and (in x a)
                            (forall p (implies (and (in p r) (consp p))
                                               (in (car p) x))))))
      :hints ((quant-rewrite :laws nil)))

; Three levels.
(thmz (equal (forall x (implies (in x a)
                                (exists y (and (in y b)
                                               (forall p
                                                 (implies
                                                  (in p (zsub q r (consp q)))
                                                  (in (cons x y) p)))))))
             (forall x (implies (in x a)
                                (exists y (and (in y b)
                                               (forall p
                                                 (implies
                                                  (and (in p r) (consp p))
                                                  (in (cons x y) p))))))))
      :hints ((quant-rewrite :laws nil)))

; The same inner call in two places.
(thmz (equal (forall x (implies (in x a)
                                (or (exists p (and (in p (zsub q r (consp q)))
                                                   (equal x (car p))))
                                    (and (in x b)
                                         (exists p
                                           (and (in p (zsub q r (consp q)))
                                                (equal x (car p))))))))
             (forall x (implies (in x a)
                                (or (exists p (and (in p r) (consp p)
                                                   (equal x (car p))))
                                    (and (in x b)
                                         (exists p (and (in p r) (consp p)
                                                        (equal x
                                                               (car p)))))))))
      :hints ((quant-rewrite :laws nil)))

; Two different inner calls that become the same one, and merge.
(thmz (equal (forall x (implies (in x a)
                                (and (exists p (and (in p (zsub q r (consp q)))
                                                    (equal x (car p))))
                                     (exists p (and (in p r) (consp p)
                                                    (equal x (car p)))))))
             (forall x (implies (in x a)
                                (exists p (and (in p r) (consp p)
                                               (equal x (car p)))))))
      :hints ((quant-rewrite :laws nil)))

; An inner call whose argument is a term in the outer bound variable.
(thmz (equal (forall x (implies (in x a)
                                (exists p (and (in p (zsub q (car x) (consp q)))
                                               (equal (cdr x) (car p))))))
             (forall x (implies (in x a)
                                (exists p (and (in p (car x)) (consp p)
                                               (equal (cdr x) (car p)))))))
      :hints ((quant-rewrite :laws nil)))

; An inner call that disappears: the one-point rule at the inner level.
(thmz (equal (forall x (implies (in x a)
                                (exists y (and (equal y (car x)) (in y b)))))
             (forall x (implies (in x a) (in (car x) b))))
      :hints ((quant-rewrite)))

; The same for an inner forall, under an exists.
(thmz (equal (exists x (and (in x a)
                            (forall y (implies (equal y (car x)) (in y b)))))
             (exists x (and (in x a) (in (car x) b))))
      :hints ((quant-rewrite)))

; Laws at the inner level: (subset a (dom r)) as a forall, with the exists of
; dom (from dom$replacement, with the outer x) turned into
; (exists y (in (cons x y) r)) by pair splitting and the one-point rule.
(thmz (equal (forall x (implies (in x a) (in x (dom r))))
             (forall x (implies (in x a) (exists y (in (cons x y) r)))))
      :hints ((quant-rewrite)))

; Five levels, the innermost exists at the bottom.  (The inner calls in each
; justification goal are replaced before ACL2 splits it into cases.)
(thmz (equal (forall x1 (implies (in x1 a)
               (forall x2 (implies (in x2 x1)
                 (forall x3 (implies (in x3 x2)
                   (forall x4 (implies (in x4 x3)
                     (exists p (and (in p (zsub q x4 (consp q)))
                                    (equal x1 (car p))))))))))))
             (forall x1 (implies (in x1 a)
               (forall x2 (implies (in x2 x1)
                 (forall x3 (implies (in x3 x2)
                   (forall x4 (implies (in x4 x3)
                     (exists p (and (in p x4) (consp p)
                                    (equal x1 (car p)))))))))))))
      :hints ((quant-rewrite :laws nil)))

;;; Merging an inner quantifier of the same kind into the outer one (a law).

(clear-quant-rewrite-globals)

(thmz (equal (forall x (implies (in x a)
                                (forall y (implies (in y b)
                                                   (in (cons x y) c)))))
             (forall (x y) (implies (and (in x a) (in y b))
                                    (in (cons x y) c))))
      :hints ((quant-rewrite)))

(thmz (equal (exists x (and (in x a) (exists y (in (cons x y) r))))
             (exists (x y) (and (in x a) (in (cons x y) r))))
      :hints ((quant-rewrite)))

(assert-event (some-laws-used :merge (@ zqr-log)))

;;; Splitting over a disjunction (a law), when each case becomes
;;; quantifier-free: the exists of in-union with (in y (pair a b)), that is
;;; (or (equal y a) (equal y b)), and the forall of inter with the same.

(defthmz in-union2-by-laws
  (equal (in x (union2 a b))
         (or (in x a) (in x b)))
  :hints ((quant-rewrite))
  :rule-classes nil)

(defthmz in-inter2-by-laws
  (equal (in x (inter2 a b))
         (and (in x a) (in x b)))
  :hints ((quant-rewrite))
  :rule-classes nil)

; A case that stays quantified becomes a call of its function (here the
; function of the right side's exists, found with its arguments in the other
; order, so that the two calls are then made the same by a cross pair).
(clear-quant-rewrite-globals)

(thmz (equal (exists y (and (in y s) (or (equal y a) (in y b))))
             (or (in a s)
                 (exists y (and (in y s) (in y b)))))
      :hints ((quant-rewrite)))

(logged (:quant-or))

(thmz (equal (forall y (implies (and (in y s) (or (equal y a) (in y b)))
                                (in x y)))
             (and (implies (in a s) (in x a))
                  (forall y (implies (and (in y s) (in y b)) (in x y)))))
      :hints ((quant-rewrite)))

;;; Non-boolean bodies are left alone: the values of two exists calls are
;;; those of their bodies at different witnesses, so they could not be proved
;;; equal.  The theorem below is true but not proved.

(clear-quant-rewrite-globals)

(acl2::must-fail
 (thmz (iff (exists x (and (in x a) (car x)))
            (exists x (and (in x a) (car (cons (car x) x)))))
       :hints ((quant-rewrite :laws nil))))

(assert-event (null (@ zqr-log)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
;;; Set-builders
;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; A zsub of a zsub becomes one zsub, by extensionality.
(thmz (equal (zsub x (zsub q r (consp q)) (in (car x) a))
             (zsub x r (and (consp x) (in (car x) a))))
      :hints ((quant-rewrite :laws nil)))

; The term of a zimg.
(thmz (equal (zimg x a (car (cons x x)))
             (zimg x a x))
      :hints ((quant-rewrite :laws nil)))

; A zimg in a zimg, whose set is rewritten.
(thmz (equal (zimg x a (zimg y (zsub q b (equal q q)) (cons x y)))
             (zimg x a (zimg y b (cons x y))))
      :hints ((quant-rewrite :laws nil)))

; A quantifier in the condition of a zsub.
(thmz (equal (zsub x a (exists p (and (in p (zsub q r (consp q)))
                                      (equal x (car p)))))
             (zsub x a (exists p (and (in p r) (consp p) (equal x (car p))))))
      :hints ((quant-rewrite :laws nil)))

; A zsub in a quantifier, not under in: (subset y s) is a quantifier too, and
; the zsub in its argument is replaced.  The two subset calls of the
; justification goal then become the same.
(thmz (equal (forall y (implies (subset y (zsub q r (in (car (cons q q)) b)))
                                (in y c)))
             (forall y (implies (subset y (zsub q r (in q b)))
                                (in y c))))
      :hints ((quant-rewrite :laws nil)))

; Two zsubs that both become restrict (base.lisp), which the theorem does
; not mention: the replacement needs (restrict$prop), which the goal does not
; have, so the hint reports it and the proof fails.  With-quant-functions adds
; it to the :props of the theorem.
(acl2::must-fail
 (defthmz two-restricts
   (equal (zsub x (zsub q r (consp q)) (in (car x) a))
          (zsub x (zsub q r (in (car q) a)) (consp x)))
   :hints ((quant-rewrite :laws nil))
   :rule-classes nil))

(with-quant-functions
 (defthmz two-restricts
   (equal (zsub x (zsub q r (consp q)) (in (car x) a))
          (zsub x (zsub q r (in (car q) a)) (consp x)))
   :hints ((quant-rewrite :laws nil))
   :rule-classes nil))

(assert-event
 (member-equal '(force (restrict$set$prop))
               (acl2::flatten-ands-in-lit
                (cadr (acl2::formula 'two-restricts nil (w state))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
;;; With other hints
;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; In-cartesian (base.lisp) with its witness hint does not prove (here, with
; this ACL2): the remaining goal has the exists of the inner image of
; cartesian at the witness.  With (quant-rewrite) after the witness hint,
; it does.
(defthmz in-cartesian-with-quant-rewrite
  (equal (in x (cartesian a b))
         (and (consp x)
              (in (car x) a)
              (in (cdr x) b)))
  :hints ((witness (zimg y b (cons (car x) y)))
          (quant-rewrite))
  :rule-classes nil)

; Without the witness, the laws do it: the exists of in-union,
;   (exists y (and (in x y) (in y (zimg x1 a (zimg y1 b (cons x1 y1)))))),
; gets the exists of the outer image merged into it (after $replacement),
; then y := (zimg y1 b (cons x1 y1)) by the one-point rule (the point
; mentions the bound x1), the exists of the inner image merged, x = (cons x1
; y1) split by the rewriter into (car x) = x1 and (cdr x) = y1, and the
; one-point rule twice leaves no bound variable.
(defthmz in-cartesian-by-laws
  (equal (in x (cartesian a b))
         (and (consp x)
              (in (car x) a)
              (in (cdr x) b)))
  :hints ((quant-rewrite))
  :rule-classes nil)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
;;; As a default hint
;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; With the hint as a default hint, no hints are needed.  Ran-restrict is
; (ran (restrict f c)); the exists of ran becomes, after
; restrict$comprehension rewrites inside it (and the laws), the right side.
(enable-quant-rewrite)

(defthmz in-ran-restrict
  (equal (in y (ran-restrict f c))
         (exists x (and (in x c) (in (cons x y) f)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
;;; Definition-time simplification
;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; (defunz-simplify name) proves name$simplified, the simplified membership
; rule, with the hint.  For dom, ran, inverse and cartesian it gives the
; theorems in-dom, in-ran, in-inverse and in-cartesian of base.lisp.

(defunz-simplify dom)

(defunz-simplify ran)
(defunz-simplify inverse)
(defunz-simplify cartesian)
(defunz-simplify ran-restrict)

; A set of this book: an image of a restriction, whose exists gets the
; laws and miniscoping.
(defunz firsts-in (r c)
  (zimg p (restrict r c) (car p)))

(defunz-simplify firsts-in)

; The rules have the expected right sides.
(defun simplified-rhs (name wrld)
  (declare (xargs :mode :program))
  (caddr (caddr (acl2::formula (packn (list name '$simplified)) nil wrld))))

(assert-event
 (equal (simplified-rhs 'inverse (w state))
        '(if (consp x) (in (cons (cdr x) (car x)) r) 'nil)))

(assert-event
 (equal (simplified-rhs 'cartesian (w state))
        '(if (consp x) (if (in (car x) a) (in (cdr x) b) 'nil) 'nil)))

; Dom's rule and firsts-in's rule have the same exists,
; (exists y (in (cons x y) r)), as a call of one function.
(assert-event
 (eq (car (simplified-rhs 'dom (w state)))
     (car (caddr (simplified-rhs 'firsts-in (w state))))))

; Pred and restrict are defuns around their set functions, so their rules
; are the membership theorems themselves: the condition of the set-builder.
(defunz-simplify pred)
(defunz-simplify restrict)

(assert-event
 (equal (caddr (acl2::formula 'pred$simplified nil (w state)))
        '(equal (in x1 (pred a x r))
                (if (in x1 a) (in (cons x1 x) r) 'nil))))

; The rule is about dom itself, so it applies when dom is disabled, as the
; theory books leave it; then the theorem below needs no other hint.  (No
; loop: the right side of the rule does not mention dom.)
(thmz (implies (in x (dom r))
               (exists y (in (cons x y) r)))
      :hints (("Goal" :in-theory (disable dom))))

;;; A function whose membership does not unfold gets no rule, with a warning,
;;; not an error.

(defstub opaque-set (x) t)

(defunz-simplify opaque-set)

(assert-event
 (not (acl2::getpropc 'opaque-set$simplified 'acl2::theorem nil (w state))))

;;; defunz with :simplify

(defunz tails-of (r)
  (zimg p (zsub q r (consp q)) (cdr (cdr p)))
  :simplify t)

(assert-event (acl2::getpropc 'tails-of$simplified 'acl2::theorem nil
                              (w state)))

; Also when the function is disabled by defundz.
(defundz heads-of (r)
  (zimg p (zsub q r (consp q)) (car (car p)))
  :simplify t)

(assert-event
 (and (acl2::getpropc 'heads-of$simplified 'acl2::theorem nil (w state))
      (not (acl2::enabled-runep '(:definition heads-of) (acl2::ens state)
                                (w state)))))

(acl2::must-fail
 (defunz all-pairs-p (r)
   (forall p (implies (in p r) (consp p)))
   :simplify t))

;;; enable-quant-rewrite and disable-quant-rewrite

; (An earlier test left (quant-rewrite) as a default hint.)
(disable-quant-rewrite)

(in-theory (disable in-ran-restrict in-ran-restrict-implies-in-cons
                    in-cons-implies-in-ran-restrict
                    in-ran-restrict-implies-in-cons-lemma))

(acl2::must-fail
 (thmz (equal (in y (ran-restrict f c))
              (exists x (and (in x c) (in (cons x y) f))))))

(enable-quant-rewrite)

(thmz (equal (in y (ran-restrict f c))
             (exists x (and (in x c) (in (cons x y) f)))))

(disable-quant-rewrite)

(acl2::must-fail
 (thmz (equal (in y (ran-restrict f c))
              (exists x (and (in x c) (in (cons x y) f))))))
