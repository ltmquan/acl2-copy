; License: A 3-clause BSD license.  See the LICENSE file distributed with ACL2.

; Rewriting inside quantifiers and set-builders.
;
; A quantifier or set-builder is an opaque call (zq$k a1 ... an), (zs$k ...)
; or (zi$k ...), so ACL2 cannot rewrite what it binds over.  The computed
; hint (quant-rewrite) does it, by congruence:
;
;   for all x, B(x) <-> B'(x)   implies   (Q x B(x)) <-> (Q x B'(x)),
;   and {x in s : u(x)} = {x in s' : u'(x)}  when  x in s & u(x) <-> x in s'
;   & u'(x), and likewise for images {t(x) : x in a}.
;
; Planning (untrusted).  At a stable goal, for each call C of a quantifier or
; set-builder in the clause (outside lambda bodies):
;
;   - Quantifier: its body (the formals replaced by the arguments of C, the
;     bound variables renamed to fresh ones) is rewritten with rewrite$
;     (tools/rewrite-dollar) in the current theory, under the hypotheses of
;     the clause that do not contain C, preserving iff.  The calls of
;     quantifiers and set-builders in the result, whose arguments may mention
;     the bound variables, are planned in the same way (recursively) and
;     replaced, and the body is rewritten again.  With the laws (the default), the
;     one-point rule and pair splitting (see "Quantifier laws") are then
;     applied, and so on a few times.  The result is looked up (in a normal
;     form, see zqr-normalize) in zq-table by the matching of
;     quantifiers.lisp, giving C'; or it is C' itself when the bound variables
;     are gone; or C' is another call in the clause whose body becomes the
;     same.
;   - Zsub {x in s : u}: the membership condition (and (in y s) u(y)), over
;     a fresh y, is simplified as a body is, and split again into a
;     conjunct (in y s') and the rest u'; C' is the zsub for s' and u'.
;   - Zimg {t(x) : x in a}: its exists, (exists x (and (in x a) (equal y
;     t(x)))) over a fresh y, is planned as a quantifier (without the laws);
;     if it becomes the exists of another image, C' is that image.  A
;     replacement set-builder must have its prop among the hypotheses, since
;     its $comprehension or $replacement rule is needed.
;
;   When there is no function for the result, it is reported (with a
;   defquants event that defines it) and C stays: a hint cannot define
;   functions.  With-quant-functions is a pre-pass that defines them, and
;   adds missing props to the theorem.
;
; Justification (proved).  The verified clause processor
; equality-substitute-clause (clause-processors/equality) replaces each C by
; C' in the clause, and adds the goal (implies (not (equal C C')) clause).
; That goal gets a :use hint:
;
;   - for quantifiers, the definitions of C and C' (C = B(w), C' = B'(w') at
;     their Skolem witnesses) and the -suff (exists) or -necc (forall)
;     theorem of each instantiated at the other's witness (through the
;     substitutions sigma and tau of the laws);
;   - for set-builders, extensionality for C and C', and the definitions of
;     (subset C C') and (subset C' C) at their witnesses.
;
; Then the verified clause processor generalize-termlist-cp
; (clause-processors/generalize) replaces the calls and the witnesses by fresh
; variables, so what is left is about the bodies at the witnesses.  The hint
; stays active in that goal: the inner calls of nested quantifiers and
; set-builders appear there, at the
; witnesses, and are replaced and justified in the same way (up to
; *zqr-depth* levels).  What remains is proved by ACL2.
;
; So nothing is trusted beyond ACL2 and two verified clause processors (no
; trust tag): the planner only proposes.

(in-package "ZF")

(include-book "base")
(include-book "clause-processors/equality" :dir :system)
(include-book "clause-processors/generalize" :dir :system)
(include-book "clause-processors/join-thms" :dir :system)
(include-book "centaur/misc/beta-reduce-full" :dir :system)
(include-book "tools/rewrite-dollar" :dir :system)
(include-book "tools/prove-dollar" :dir :system)

;;; Display.  Clause-processors/generalize includes std/util/define, which
;;; sets untranslate-preprocess (see the warning in quantifiers.lisp), so
;;; calls of zq$n would print as calls.  (install-zq-display) defines a
;;; function that tries the display of quantifiers.lisp first and then the
;;; untranslate-preprocess installed when it runs, and installs it.  This
;;; book runs it once, after its includes, so the previous function is
;;; define's.  A later book that installs its own untranslate-preprocess can
;;; run (install-zq-display) again to chain the two.
;;;
;;; The previous function is fixed when the event runs (when a book is
;;; certified), not read when the book is included: ACL2 calls the
;;; preprocessor with only the term and the world, and calling a function
;;; named in a table needs ev-fncall-w, which is untouchable without a trust
;;; tag.

(defun zqr-display-fn-name (n wrld)
  (declare (xargs :mode :program))
  (let ((name (packn (list 'zqr-untranslate-preprocess- n))))
    (if (acl2::function-symbolp name wrld)
        (zqr-display-fn-name (1+ n) wrld)
      name)))

(defmacro install-zq-display ()
  `(make-event
    (let* ((wrld (w state))
           (prev (cdr (assoc-eq 'acl2::untranslate-preprocess
                                (table-alist
                                 'acl2::user-defined-functions-table wrld))))
           (name (zqr-display-fn-name 1 wrld)))
      `(progn
         (defun ,name (term wrld)
           (declare (xargs :mode :program))
           (or (zq-untranslate-preprocess term wrld)
               ,(and prev
                     (not (eq prev 'zq-untranslate-preprocess))
                     `(,prev term wrld))))
         (table acl2::user-defined-functions-table
                'acl2::untranslate-preprocess
                ',name)))))

(install-zq-display)

;;; A verified clause processor for beta-reduction (with beta-reduce-full of
;;; centaur/misc/beta-reduce-full).  A justification goal gets the
;;; definitions of the calls as lets; after beta-reduction their inner calls
;;; appear at the witnesses, where they can be replaced before ACL2 splits the
;;; goal into cases.

(defevaluator zqr-ev zqr-ev-lst ((if a b c)) :namedp t)

(acl2::def-join-thms zqr-ev)

(defthm zqr-ev-of-beta-reduce-full
  (implies (pseudo-termp x)
           (equal (zqr-ev (acl2::beta-reduce-full x) a)
                  (zqr-ev x a)))
  :hints (("Goal" :use ((:instance
                         (:functional-instance
                          acl2::beta-reduce-full-correct
                          (acl2::beta-eval zqr-ev)
                          (acl2::beta-eval-list zqr-ev-lst))
                         (acl2::x x)
                         (acl2::a a))))
          (and stable-under-simplificationp
               '(:in-theory (enable zqr-ev-of-fncall-args
                                    zqr-ev-of-nonsymbol-atom
                                    zqr-ev-of-bad-fncall)))))

(defthm zqr-ev-disjoin-of-beta-reduce-full-list
  (implies (pseudo-term-listp x)
           (iff (zqr-ev (acl2::disjoin (acl2::beta-reduce-full-list x)) a)
                (zqr-ev (acl2::disjoin x) a)))
  :hints (("Goal" :induct (len x))))

(defun zqr-beta-cp (clause)
  (declare (xargs :guard (pseudo-term-listp clause)))
  (list (acl2::beta-reduce-full-list clause)))

(defthm zqr-beta-cp-correct
  (implies (and (pseudo-term-listp clause)
                (alistp a)
                (zqr-ev (acl2::conjoin-clauses (zqr-beta-cp clause)) a))
           (zqr-ev (acl2::disjoin clause) a))
  :rule-classes :clause-processor)

;;; Information about a quantified function, from zq-table.

(defun zqr-entry (fn alist)
  (declare (xargs :mode :program))
  (cond ((endp alist) nil)
        ((and (consp (car alist))
              (consp (cdar alist))
              (eq (car (cdar alist)) fn))
         (cdar alist))
        (t (zqr-entry fn (cdr alist)))))

(defun zqr-info (fn wrld)

; (formals kind bound tbody thm witness) for a function in zq-table, or nil.

  (declare (xargs :mode :program))
  (let* ((alist (table-alist 'zq-table wrld))
         (info (zq-quant-info-1 fn alist))
         (val (zqr-entry fn alist)))
    (and info
         (mv-let (erp tbody)
           (acl2::translate-cmp (nth 4 val) t nil t 'zqr-info wrld
                                (acl2::default-state-vars nil))
           (and (not erp)
                (list (nth 0 info) (nth 1 info) (nth 2 info) tbody
                      (nth 3 info) (zq-witness-name fn (nth 6 val))))))))

;;; Names that the code depends on, from defun-sk and base.lisp, all
;;; here:
;;;
;;;   - the Skolem witness of a quantified function, zq-witness-name in
;;;     quantifiers.lisp (fn-WITNESS unless :skolem-name), returns the value of
;;;     the bound variable, or for several bound variables a list of their
;;;     values (as defun-sk does: mv-nth of the witness);
;;;   - the -suff/-necc theorem, recorded in zq-table (nth 3 of
;;;     zq-quant-info-1);
;;;   - for a set-builder fn, its prop fn$PROP, and for an image fn its exists
;;;     zimg-exists-name (base.lisp).

(defun zqr-mv-nths (i n term)
  (declare (xargs :mode :program))
  (if (>= i n)
      nil
    (cons `(mv-nth ',i ,term) (zqr-mv-nths (1+ i) n term))))

(defun zqr-witnesses (info call)

; The terms for the bound variables given by the Skolem witness of call:
; (witness . args) for one bound variable, else its mv-nth components.

  (declare (xargs :mode :program))
  (let ((w (cons (nth 5 info) (cdr call)))
        (bound (nth 2 info)))
    (if (null (cdr bound))
        (list w)
      (zqr-mv-nths 0 (len bound) w))))

(defun zqr-prop-name (fn)
  (declare (xargs :mode :program))
  (suffix-symbol "$PROP" fn))

;;; Finding the call for a body.  The rewriter does not give bodies in the
;;; form that translate gives them (for example, implies and and become
;;; nested ifs), so bodies are compared in a normal form: (implies a b),
;;; (not a) and (or a b) become ifs, (if a 't 'nil) becomes a,
;;; (or (not h) c) becomes (implies h c), (if a 'nil c) becomes (and (not
;;; a) c), (equal x (if (consp x) x '(nil))) becomes (consp x), conjunctions
;;; are associated to the right and their conjuncts sorted (by shape, see
;;; zqr-shape), and nested implications become one with a conjunction.
;;; This is a heuristic for finding a candidate only, as the equality is
;;; proved later.

(defun zqr-conjuncts (term)
  (declare (xargs :mode :program))
  (case-match term
    (('if a b ''nil) (append (zqr-conjuncts a) (zqr-conjuncts b)))
    (& (list term))))

(defun zqr-conjoin (terms)
  (declare (xargs :mode :program))
  (cond ((endp terms) acl2::*t*)
        ((endp (cdr terms)) (car terms))
        (t `(if ,(car terms) ,(zqr-conjoin (cdr terms)) 'nil))))

(mutual-recursion
 (defun zqr-shape (term)

; Term with its variables replaced by v: conjuncts are sorted by shape, so
; that the order of conjuncts is mostly the same in formulas compared for
; equality (zqr-same-conjuncts).  Matching against zq-table does not depend on
; it (zqr-match).

   (declare (xargs :mode :program))
   (cond ((acl2::variablep term) 'v)
         ((acl2::fquotep term) term)
         (t (cons (car term) (zqr-shape-lst (cdr term))))))
 (defun zqr-shape-lst (terms)
   (declare (xargs :mode :program))
   (if (endp terms)
       nil
     (cons (zqr-shape (car terms)) (zqr-shape-lst (cdr terms))))))

(defun zqr-insert-by-shape (x xs)
  (declare (xargs :mode :program))
  (cond ((endp xs) (list x))
        ((lexorder (zqr-shape x) (zqr-shape (car xs))) (cons x xs))
        (t (cons (car xs) (zqr-insert-by-shape x (cdr xs))))))

(defun zqr-sort-by-shape (xs)

; A stable insertion sort.

  (declare (xargs :mode :program))
  (if (endp xs)
      nil
    (zqr-insert-by-shape (car xs) (zqr-sort-by-shape (cdr xs)))))

(defun zqr-conjoin-normal (terms)

; The conjunction of terms without repeated conjuncts, for zqr-normalize.

  (declare (xargs :mode :program))
  (zqr-conjoin (remove-duplicates-equal terms)))

(mutual-recursion
 (defun zqr-normalize (term)
   (declare (xargs :mode :program))
   (cond
    ((or (acl2::variablep term) (acl2::fquotep term)) term)
    ((consp (car term))
     (cons (car term) (zqr-normalize-lst (cdr term))))
    ((eq (car term) 'implies)
     (zqr-normalize `(if ,(cadr term) ,(caddr term) 't)))
    ((eq (car term) 'not)
     (zqr-normalize `(if ,(cadr term) 'nil 't)))
    ((eq (car term) 'if)
     (let* ((a (zqr-normalize (cadr term)))
            (b (zqr-normalize (caddr term)))
            (c (zqr-normalize (cadddr term)))
            (b (if (equal b a) acl2::*t* b)))
       (cond ((and (consp a)
                   (eq (car a) 'if)
                   (equal (caddr a) acl2::*nil*)
                   (equal (cadddr a) acl2::*t*)
                   (equal b acl2::*t*))
              ; (or (not h) c), that is (if (not h) 't c), is (implies h c).
              (zqr-normalize (list 'if (cadr a) c b)))
             ((and (equal b acl2::*nil*)
                   (not (equal c acl2::*t*))
                   (not (equal c acl2::*nil*)))
              ; (if a 'nil c) is (and (not a) c).
              (zqr-conjoin-normal (zqr-sort-by-shape
                            (cons (list 'if a acl2::*nil* acl2::*t*)
                                  (zqr-conjuncts c)))))
             ((and (equal b acl2::*t*) (equal c acl2::*nil*)) a)
             ((equal c acl2::*nil*)
              (zqr-conjoin-normal (zqr-sort-by-shape
                            (append (zqr-conjuncts a) (zqr-conjuncts b)))))
             ; (implies a (implies b2 p)) is (implies (and a b2) p).
             ((and (equal c acl2::*t*)
                   (consp b)
                   (eq (car b) 'if)
                   (equal (cadddr b) acl2::*t*))
              (list 'if
                    (zqr-conjoin-normal (zqr-sort-by-shape
                                  (append (zqr-conjuncts a)
                                          (zqr-conjuncts (cadr b)))))
                    (caddr b)
                    acl2::*t*))
             (t (list 'if a b c)))))
    ((and (eq (car term) 'equal)
          (equal (caddr term)
                 `(if (consp ,(cadr term)) ,(cadr term) '(nil))))
     ; The rewriter's form of (equal x (cons (car x) (cdr x))).
     `(consp ,(cadr term)))
    (t (cons (car term) (zqr-normalize-lst (cdr term))))))
 (defun zqr-normalize-lst (terms)
   (declare (xargs :mode :program))
   (if (endp terms)
       nil
     (cons (zqr-normalize (car terms)) (zqr-normalize-lst (cdr terms))))))

(defun zqr-norm-cands (cands)

; Cands as for zq-match-cands, (key name . rank), with normalized bodies.

  (declare (xargs :mode :program))
  (if (endp cands)
      nil
    (let ((key (car (car cands))))
      (cons (cons (if (and (true-listp key) (eql (len key) 4))
                      (list (nth 0 key) (nth 1 key) (nth 2 key)
                            (zqr-normalize (nth 3 key)))
                    key)
                  (cdr (car cands)))
            (zqr-norm-cands (cdr cands))))))

(defun zqr-canonical-bound-p (x)

; X is a canonical bound variable of a key, zq-b0, zq-b1, ...
; (zq-canonical-vars); the other variables of keys are zq-f0, zq-f1, ...

  (declare (xargs :mode :program))
  (let ((s (symbol-name x)))
    (and (< 4 (length s))
         (equal (subseq s 0 4) "ZQ-B"))))

(defun zqr-or-disjuncts (term)
  (declare (xargs :mode :program))
  (case-match term
    (('if a ''t b) (append (zqr-or-disjuncts a) (zqr-or-disjuncts b)))
    (& (list term))))

;;; Matching a key of zq-table or zfc-table against a formula: one-way
;;; unification, as in subsumption of clauses (subsumes in ACL2's
;;; simplify.lisp), where conjunctions and disjunctions are sets: their
;;; members are matched one-to-one in any order, with backtracking.  The bound
;;; variables of the key match the bound variables bvars of the formula,
;;; one-to-one, and its other variables match terms without bvars.  So the
;;; names and order of the bound variables, and the order of conjuncts and
;;; disjuncts, do not matter.  The result is the list of all matching alists.

(mutual-recursion
 (defun zqr-match (pat term alist bvars)
   (declare (xargs :mode :program))
   (cond
    ((acl2::variablep pat)
     (let ((pair (assoc-eq pat alist)))
       (cond (pair (and (equal (cdr pair) term) (list alist)))
             ((zqr-canonical-bound-p pat)
              (and (member-eq term bvars)
                   (not (rassoc-eq term alist))
                   (list (acons pat term alist))))
             ((intersectp-eq bvars (acl2::all-vars term)) nil)
             (t (list (acons pat term alist))))))
    ((acl2::fquotep pat) (and (equal pat term) (list alist)))
    ((or (acl2::variablep term) (acl2::fquotep term)) nil)
    ((and (eq (car pat) 'if) (eq (car term) 'if)
          (equal (cadddr pat) acl2::*nil*) (equal (cadddr term) acl2::*nil*))
     (zqr-match-set (zqr-conjuncts pat) (zqr-conjuncts term) alist bvars))
    ((and (eq (car pat) 'if) (eq (car term) 'if)
          (equal (caddr pat) acl2::*t*) (equal (caddr term) acl2::*t*))
     (zqr-match-set (zqr-or-disjuncts pat) (zqr-or-disjuncts term) alist
                    bvars))
    ((equal (car pat) (car term))
     (zqr-match-lst (cdr pat) (cdr term) (list alist) bvars))
    (t nil)))
 (defun zqr-match-lst (pats terms alists bvars)

; The alists extending one of alists that match pats with terms.

   (declare (xargs :mode :program))
   (cond ((or (endp alists) (not (eql (len pats) (len terms)))) nil)
         ((endp pats) alists)
         (t (zqr-match-lst (cdr pats) (cdr terms)
                           (zqr-match-each (car pats) (car terms) alists
                                           bvars)
                           bvars))))
 (defun zqr-match-each (pat term alists bvars)
   (declare (xargs :mode :program))
   (if (endp alists)
       nil
     (append (zqr-match pat term (car alists) bvars)
             (zqr-match-each pat term (cdr alists) bvars))))
 (defun zqr-match-set (pats terms alist bvars)

; Pats matched one-to-one with terms, in any order.

   (declare (xargs :mode :program))
   (cond ((not (eql (len pats) (len terms))) nil)
         ((endp pats) (list alist))
         (t (zqr-match-set-1 (car pats) (cdr pats) terms terms alist bvars))))
 (defun zqr-match-set-1 (pat pats rest terms alist bvars)

; Pat matched with a member of rest, and pats with the other terms.

   (declare (xargs :mode :program))
   (if (endp rest)
       nil
     (append (zqr-match-set-rest (zqr-match pat (car rest) alist bvars)
                                 pats (remove1-equal (car rest) terms) bvars)
             (zqr-match-set-1 pat pats (cdr rest) terms alist bvars))))
 (defun zqr-match-set-rest (alists pats terms bvars)
   (declare (xargs :mode :program))
   (if (endp alists)
       nil
     (append (zqr-match-set pats terms (car alists) bvars)
             (zqr-match-set-rest (cdr alists) pats terms bvars)))))

(defun zqr-bound-order (i n alist bvars)

; The bvars that zq-b<i>, ..., zq-b<n-1> match, in order; a bound variable
; that the key does not mention takes an unused member of bvars.

  (declare (xargs :mode :program))
  (if (>= i n)
      nil
    (let* ((v (cdr (assoc-eq (acl2::packn (list 'zq-b i)) alist)))
           (rest (zqr-bound-order (1+ i) n alist bvars)))
      (cons (or v (car (set-difference-eq
                        bvars (append rest (strip-cdrs alist)))))
            rest))))

(defun zqr-match-cands (cands header terms bvars best)

; As zq-match-cands, but by zqr-match: best is nil or (name actuals size rank
; alist).

  (declare (xargs :mode :program))
  (if (endp cands)
      best
    (let* ((key (car (car cands)))
           (shape (and (consp key) (zq-key-shape key)))
           (alist (and shape
                       (equal (nth 0 shape) header)
                       (natp (nth 1 shape))
                       (car (zqr-match-lst (nth 2 shape) terms (list nil)
                                           bvars))))
           (actuals (if alist
                        (zq-match-actuals (zq-fvars (nth 1 shape)) alist
                                          bvars)
                      :fail))
           (size (and (not (eq actuals :fail)) (zq-actuals-size actuals))))
      (zqr-match-cands (cdr cands) header terms bvars
                       (if (and size
                                (zq-better-match size (cddr (car cands)) best))
                           (list (cadr (car cands)) actuals size
                                 (cddr (car cands)) alist)
                         best)))))

(defun zqr-find (kind bound tbody wrld)

; Nil, or (call . bound') where bound' is a permutation of bound and call is
; a call of a function in zq-table whose formula, normalized, matches the
; normalized formula (kind bound' tbody) (zqr-match).

  (declare (xargs :mode :program))
  (let ((best (zqr-match-cands
               (zqr-norm-cands
                (zq-table-cands (table-alist 'zq-table wrld) nil wrld))
               (list kind (len bound))
               (list (zqr-normalize tbody))
               bound nil)))
    (and best
         (cons (cons (nth 0 best) (nth 1 best))
               (zqr-bound-order 0 (len bound) (nth 4 best) bound)))))

(mutual-recursion
 (defun zqr-replace (x alist)

; Replace the subterms of x that are keys of alist (outside lambda bodies).

   (declare (xargs :mode :program))
   (let ((pair (assoc-equal x alist)))
     (cond (pair (cdr pair))
           ((or (atom x) (eq (car x) 'quote)) x)
           (t (cons (car x) (zqr-replace-lst (cdr x) alist))))))
 (defun zqr-replace-lst (x alist)
   (declare (xargs :mode :program))
   (if (endp x)
       nil
     (cons (zqr-replace (car x) alist) (zqr-replace-lst (cdr x) alist)))))

;;; Quantifier laws.  A step changes the bound variables X to Y and the body
;;; B to N, with substitutions sigma (X to terms over Y) and tau (Y to terms
;;; over X) such that, for exists, B(sigma) <-> N and B -> N(tau), so that
;;; (exists X B) <-> (exists Y N); dually for forall.

(defun zqr-guard-conjuncts (kind tbody)

; The conjuncts that restrict the bound variables: of the body for exists, of
; the hypothesis for forall.

  (declare (xargs :mode :program))
  (if (eq kind 'exists)
      (zqr-conjuncts tbody)
    (case-match tbody
      (('if h & ''t) (zqr-conjuncts h))
      (('implies h &) (zqr-conjuncts h))
      (& nil))))

(defun zqr-cons-path (x tree term)

; If x occurs in the cons tree tree (as a leaf reached through conses), the
; car/cdr path of term to it: from (equal term tree), x is that path.

  (declare (xargs :mode :program))
  (cond ((eq tree x) term)
        ((and (consp tree) (eq (car tree) 'cons))
         (or (zqr-cons-path x (cadr tree) `(car ,term))
             (zqr-cons-path x (caddr tree) `(cdr ,term))))
        (t nil)))

(defun zqr-point-1 (x conjuncts)

; A term t with (equal x t) or (equal t x) among conjuncts, x not in t.  T
; may mention the other bound variables: x := t is still the one-point rule
; for x, and the others stay bound.  More generally, x may be a leaf of a
; cons tree equated to a term u that does not mention x: then t is the
; car/cdr path of u to x.  And (not x) gives t = nil.

  (declare (xargs :mode :program))
  (if (endp conjuncts)
      nil
    (let ((c (car conjuncts)))
      (or (case-match c
            (('equal a b)
             (cond ((and (eq a x) (not (acl2::occur x b))) b)
                   ((and (eq b x) (not (acl2::occur x a))) a)
                   ((not (acl2::occur x b)) (zqr-cons-path x a b))
                   ((not (acl2::occur x a)) (zqr-cons-path x b a))
                   (t nil)))
            ; (not x), normalized: x is nil.
            (('if !x ''nil ''t) acl2::*nil*)
            (& nil))
          (zqr-point-1 x (cdr conjuncts))))))

(defun zqr-one-point (xs conjuncts)

; (x . t) for the first x in xs that has a point t, or nil.

  (declare (xargs :mode :program))
  (if (endp xs)
      nil
    (let ((tt (zqr-point-1 (car xs) conjuncts)))
      (if tt
          (cons (car xs) tt)
        (zqr-one-point (cdr xs) conjuncts)))))

(defun zqr-pair-var (xs conjuncts)

; The first x in xs with the conjunct (consp x).

  (declare (xargs :mode :program))
  (cond ((endp xs) nil)
        ((member-equal `(consp ,(car xs)) conjuncts)
         (car xs))
        (t (zqr-pair-var (cdr xs) conjuncts))))

(defun zqr-subst-compose (sigma1 sigma2)

; The substitution sigma1 followed by sigma2.

  (declare (xargs :mode :program))
  (if (endp sigma1)
      nil
    (acons (caar sigma1)
           (acl2::sublis-var sigma2 (cdar sigma1))
           (zqr-subst-compose (cdr sigma1) sigma2))))

(defun zqr-identity (vars)
  (declare (xargs :mode :program))
  (pairlis$ vars vars))

(defun zqr-merge-call (kind bound conjuncts wrld)

; For merging: a conjunct that is a call of a quantifier of the same kind,
; whose arguments mention bound.

  (declare (xargs :mode :program))
  (if (endp conjuncts)
      nil
    (let* ((c (car conjuncts))
           (info (and (consp c) (symbolp (car c)) (zqr-info (car c) wrld))))
      (if (and info
               (eq (nth 1 info) kind)
               (intersectp-eq bound (acl2::all-vars c)))
          c
        (zqr-merge-call kind bound (cdr conjuncts) wrld)))))

(defun zqr-merge-candidates (kind tbody)

; The places where an inner quantifier can be merged: the conjuncts of an
; exists body, the conclusion of a forall body.

  (declare (xargs :mode :program))
  (if (eq kind 'exists)
      (zqr-conjuncts tbody)
    (case-match tbody
      (('if & p ''t) (list p))
      (& (list tbody)))))

(defun zqr-law-step (kind bound tbody avoid laws wrld)

; One law applied to (kind bound tbody), or nil: (law bound2 body2 sigma tau
; extras), where sigma maps bound to terms over bound2, tau maps bound2 to
; terms over bound, and extras are more facts that the justification needs:
; (:def call) with call over bound, the definition of call, and (:thm call
; terms) with call and terms over bound2, the -suff/-necc theorem of call
; with terms for its bound variables.

  (declare (xargs :mode :program))
  (let* ((conjuncts (zqr-guard-conjuncts kind tbody))
         (pt (zqr-one-point bound conjuncts)))
    (if pt
        (let* ((x (car pt))
               (bound2 (remove1-eq x bound)))
          (list :one-point bound2
                (acl2::sublis-var (list pt) tbody)
                (cons pt (zqr-identity bound2))
                (zqr-identity bound2)
                nil))
      (let ((p (zqr-pair-var bound conjuncts)))
        (if p
            (let* ((a (zq-fresh-var (packn-pos (list p '-a) p) avoid 0))
                   (b (zq-fresh-var (packn-pos (list p '-b) p)
                                    (cons a avoid) 0))
                   (bound2 (append (remove1-eq p bound) (list a b))))
              (list :pair-split bound2
                    (acl2::sublis-var (list (cons p `(cons ,a ,b))) tbody)
                    (acons p `(cons ,a ,b)
                           (zqr-identity (remove1-eq p bound)))
                    (list* (cons a `(car ,p)) (cons b `(cdr ,p))
                           (zqr-identity (remove1-eq p bound)))
                    nil))
          ; Merging (with :merge in laws): (exists X (and ... (exists Z E)
          ; ...)) <-> (exists X+Z (and ... E ...)), and (forall X (implies H
          ; (forall Z E))) <-> (forall X+Z (implies H E)).
          (let ((d (and (member-eq :merge laws)
                        (zqr-merge-call kind bound
                                        (zqr-merge-candidates kind tbody)
                                        wrld))))
            (and d
                 (let* ((dinfo (zqr-info (car d) wrld))
                        (ren (zq-fresh-vars (nth 2 dinfo)
                                            (union-eq bound avoid)))
                        (z (strip-cdrs ren))
                        (e (acl2::sublis-var
                            (append ren (pairlis$ (nth 0 dinfo) (cdr d)))
                            (nth 3 dinfo)))
                        (bound2 (append bound z)))
                   (list :merge bound2
                         (zqr-replace tbody (list (cons d e)))
                         (zqr-identity bound)
                         (append (zqr-identity bound)
                                 (pairlis$ z (zqr-witnesses dinfo d)))
                         (list (list :def d)
                               (list :thm d z)))))))))))

(defun zqr-map-extras (extras def-alist thm-alist)

; Apply def-alist to the :def extras and thm-alist to the :thm extras.

  (declare (xargs :mode :program))
  (if (endp extras)
      nil
    (let ((e (car extras)))
      (cons (if (eq (car e) :def)
                (list :def (acl2::sublis-var def-alist (cadr e)))
              (list :thm (acl2::sublis-var thm-alist (cadr e))
                    (acl2::sublis-var-lst thm-alist (caddr e))))
            (zqr-map-extras (cdr extras) def-alist thm-alist)))))

;;; Set-builders, from zfc-table.

(defun zqr-set-entry (fn alist)

; The zfc-table value (zsub fn args x s u guard) or (zimg fn args x a term
; guard) for fn, or nil.

  (declare (xargs :mode :program))
  (cond ((endp alist) nil)
        ((and (consp (car alist))
              (true-listp (cdar alist))
              (member-eq (car (cdar alist)) '(zsub zimg))
              (eq (nth 1 (cdar alist)) fn))
         (cdar alist))
        (t (zqr-set-entry fn (cdr alist)))))

(defun zqr-set-info (fn wrld)

; (tag formals x ts tu prop) for a set-builder fn, with ts and tu translated:
; tag is :zsub (ts the set, tu the condition) or :zimg (ts the set, tu the
; term).  Nil if fn is not a set-builder.

  (declare (xargs :mode :program))
  (let ((val (zqr-set-entry fn (table-alist 'zfc-table wrld))))
    (and val
         (mv-let (erp1 ts)
           (acl2::translate-cmp (nth 4 val) t nil t 'zqr-set-info wrld
                                (acl2::default-state-vars nil))
           (mv-let (erp2 tu)
             (acl2::translate-cmp (nth 5 val) t nil t 'zqr-set-info wrld
                                  (acl2::default-state-vars nil))
             (and (not erp1) (not erp2)
                  (list (if (eq (car val) 'zsub) :zsub :zimg)
                        (nth 2 val) (nth 3 val) ts tu
                        (zqr-prop-name fn))))))))

(defun zqr-zimg-of-exists (fn alist)

; The zimg whose exists function is fn, or nil.

  (declare (xargs :mode :program))
  (cond ((endp alist) nil)
        ((and (consp (car alist))
              (true-listp (cdar alist))
              (eq (car (cdar alist)) 'zimg)
              (symbolp (nth 1 (cdar alist)))
              (eq (zimg-exists-name (nth 1 (cdar alist))) fn))
         (nth 1 (cdar alist)))
        (t (zqr-zimg-of-exists fn (cdr alist)))))

;;; Calls of quantified functions and set-builders (binders), outside lambda
;;; bodies, inner calls first.

(defun zqr-binder-names-q (alist)
  (declare (xargs :mode :program))
  (cond ((endp alist) nil)
        ((and (consp (car alist)) (consp (cdar alist))
              (symbolp (car (cdar alist))))
         (cons (car (cdar alist)) (zqr-binder-names-q (cdr alist))))
        (t (zqr-binder-names-q (cdr alist)))))

(defun zqr-binder-names-s (alist)
  (declare (xargs :mode :program))
  (cond ((endp alist) nil)
        ((and (consp (car alist))
              (true-listp (cdar alist))
              (member-eq (car (cdar alist)) '(zsub zimg)))
         (cons (nth 1 (cdar alist)) (zqr-binder-names-s (cdr alist))))
        (t (zqr-binder-names-s (cdr alist)))))

(defun zqr-binder-names (wrld)
  (declare (xargs :mode :program))
  (append (zqr-binder-names-q (table-alist 'zq-table wrld))
          (zqr-binder-names-s (table-alist 'zfc-table wrld))))

(mutual-recursion
 (defun zqr-calls-term (x names acc)
   (declare (xargs :mode :program))
   (cond ((or (atom x) (eq (car x) 'quote)) acc)
         (t (let ((acc (zqr-calls-lst (cdr x) names acc)))
              (if (and (symbolp (car x))
                       (member-eq (car x) names)
                       (not (member-equal x acc)))
                  (append acc (list x))
                acc)))))
 (defun zqr-calls-lst (x names acc)
   (declare (xargs :mode :program))
   (if (endp x)
       acc
     (zqr-calls-lst (cdr x) names (zqr-calls-term (car x) names acc)))))

(defun zqr-hyps (call clause)

; The hypotheses of clause for rewriting inside call: the negations of the
; literals that do not contain call.

  (declare (xargs :mode :program))
  (cond ((endp clause) nil)
        ((acl2::occur call (car clause)) (zqr-hyps call (cdr clause)))
        (t (cons (acl2::dumb-negate-lit (car clause))
                 (zqr-hyps call (cdr clause))))))

;;; Finding a set-builder for a normalized set and condition (or term).

(defun zqr-norm-set-cands (cands)

; Cands as for zq-match-cands, (key name . rank) with key (tag nargs ts tu),
; with tu normalized.

  (declare (xargs :mode :program))
  (if (endp cands)
      nil
    (let ((key (car (car cands))))
      (cons (cons (if (and (true-listp key) (eql (len key) 4))
                      (list (nth 0 key) (nth 1 key) (nth 2 key)
                            (zqr-normalize (nth 3 key)))
                    key)
                  (cdr (car cands)))
            (zqr-norm-set-cands (cdr cands))))))

(defun zqr-find-set (tag xv ts tu wrld)

; Nil, or a call of a set-builder of kind tag (:zsub or :zimg) for the set
; ts and the normalized condition or term tu, over the variable xv.

  (declare (xargs :mode :program))
  (let ((best (zqr-match-cands
               (zqr-norm-set-cands
                (zs-table-cands (table-alist 'zfc-table wrld) wrld))
               (list tag)
               (list ts (zqr-normalize tu))
               (list xv) nil)))
    (and best (cons (nth 0 best) (nth 1 best)))))

;;; Reports: formulas that have no function, and props that a replacement
;;; set-builder needs but the goal does not assume.  They are printed and
;;; recorded in state globals, for with-quant-functions.

(defun zqr-global (name state)
  (declare (xargs :mode :program :stobjs state))
  (and (f-boundp-global name state)
       (f-get-global name state)))

(defun zqr-note-missing (formula state)
  (declare (xargs :mode :program :stobjs state))
  (let ((old (zqr-global 'zqr-missing state)))
    (if (member-equal formula old)
        state
      (prog2$
       (cw "~|Quant-rewrite: no function matches~%  ~x0~%Define one first, ~
            for example with~%  ~x1~%or use with-quant-functions.~%"
           formula (list 'defquants formula))
       (f-put-global 'zqr-missing (append old (list formula)) state)))))

(defun zqr-note-prop (prop state)
  (declare (xargs :mode :program :stobjs state))
  (let ((old (zqr-global 'zqr-missing-props state)))
    (if (member-eq prop old)
        state
      (prog2$
       (cw "~|Quant-rewrite: a set-builder needs the hypothesis ~x0, which ~
            the goal does not have.  Add ~x0 to the :props of the theorem, ~
            or use with-quant-functions.~%"
           (list prop))
       (f-put-global 'zqr-missing-props (append old (list prop)) state)))))

(defun zqr-untranslate (term wrld)

; Term untranslated for an event: with the display outside quant mode, and
; without the installed untranslate-preprocess, which in quant mode adds
; :quant to calls.

  (declare (xargs :mode :program))
  (acl2::untranslate1 (let ((d (zq-plain-display term wrld)))
                        (or d term))
                      nil (acl2::untrans-table wrld) nil wrld))

(defun zqr-quant-formula (kind bound body wrld)
  (declare (xargs :mode :program))
  (list kind
        (if (cdr bound) bound (car bound))
        (zqr-untranslate body wrld)))

(defun zqr-add-used (law states)
  (declare (xargs :mode :program))
  (if (endp states)
      nil
    (let ((st (car states)))
      (cons (list (nth 0 st) (nth 1 st) (nth 2 st) (nth 3 st)
                  (cons law (nth 4 st)) (nth 5 st))
            (zqr-add-used law (cdr states))))))

;;; Booleans.  The equality of a call and its replacement is proved, but the
;;; bodies are rewritten preserving only iff.  Two exists calls with
;;; non-boolean bodies return the values of their bodies at different
;;; witnesses, so they may differ even when the bodies are iff-equivalent at
;;; every point.  So only calls whose bodies are boolean (by type-set) are
;;; planned, and only boolean replacements are taken.

(defun zqr-boolean-p (term ens wrld)
  (declare (xargs :mode :program))
  (mv-let (ts ttree)
    (acl2::type-set term nil nil nil ens wrld nil nil nil)
    (declare (ignore ttree))
    (acl2::ts-subsetp ts acl2::*ts-boolean*)))

(defun zqr-boolean-fn-p (fn ens wrld)

; The body of the quantified function fn is boolean.

  (declare (xargs :mode :program))
  (let ((info (zqr-info fn wrld)))
    (and info (zqr-boolean-p (nth 3 info) ens wrld))))

(defun zqr-choose-state (states kind call ens wrld)

; The first (most simplified) state with a replacement: (new (bound2 . sigma)
; tau used extras), with used starting with :const when the bound variables
; are gone; or :same if a state gives call itself; or nil.  The replacement
; must be boolean.

  (declare (xargs :mode :program))
  (if (endp states)
      nil
    (let* ((st (car states))
           (bound2 (nth 0 st))
           (new (nth 1 st)))
      (if (not (intersectp-eq bound2 (acl2::all-vars new)))
          (if (zqr-boolean-p new ens wrld)
              (list new (cons bound2 (nth 2 st)) nil (cons :const (nth 4 st))
                    (nth 5 st))
            (zqr-choose-state (cdr states) kind call ens wrld))
        (let* ((fp (zqr-find kind bound2 new wrld))
               (found (car fp)))
          (cond ((equal found call) :same)
                ((and found (zqr-boolean-fn-p (car found) ens wrld))
                 (list found (cons (cdr fp) (nth 2 st)) (nth 3 st)
                       (nth 4 st) (nth 5 st)))
                (t (zqr-choose-state (cdr states) kind call ens wrld))))))))

;;; Splitting over a disjunction (a law, used when nothing else gives a
;;; replacement): (exists X (and ... (or q1 q2) ...)) is the or of the
;;; exists of the cases, and (forall X (implies (and ... (or h1 h2) ...) p))
;;; the and of the foralls.  It is used only when every case becomes
;;; quantifier-free.

(defun zqr-or-split-conjuncts (before after)

; Before and after the first conjunct with several disjuncts: (before
; disjuncts after), or nil.

  (declare (xargs :mode :program))
  (if (endp after)
      nil
    (let ((ds (zqr-or-disjuncts (car after))))
      (if (cdr ds)
          (list (reverse before) ds (cdr after))
        (zqr-or-split-conjuncts (cons (car after) before) (cdr after))))))

(defun zqr-or-case-bodies (kind before ds after p)
  (declare (xargs :mode :program))
  (if (endp ds)
      nil
    (let ((c (zqr-conjoin (append before (zqr-conjuncts (car ds)) after))))
      (cons (if (eq kind 'exists) c `(if ,c ,p 't))
            (zqr-or-case-bodies kind before (cdr ds) after p)))))

(defun zqr-or-split-bodies (kind tbody)
  (declare (xargs :mode :program))
  (if (eq kind 'exists)
      (let ((sp (zqr-or-split-conjuncts nil (zqr-conjuncts tbody))))
        (and sp (zqr-or-case-bodies kind (nth 0 sp) (nth 1 sp) (nth 2 sp)
                                    nil)))
    (case-match tbody
      (('if h p ''t)
       (let ((sp (zqr-or-split-conjuncts nil (zqr-conjuncts h))))
         (and sp (zqr-or-case-bodies kind (nth 0 sp) (nth 1 sp) (nth 2 sp)
                                     p))))
      (& nil))))

(defun zqr-disjoin (terms)
  (declare (xargs :mode :program))
  (cond ((endp terms) acl2::*nil*)
        ((endp (cdr terms)) (car terms))
        (t `(if ,(car terms) 't ,(zqr-disjoin (cdr terms))))))

(defun zqr-nil-alist (vars)
  (declare (xargs :mode :program))
  (pairlis$ vars (make-list (len vars) :initial-element acl2::*nil*)))

(defun zqr-or-case (st0 ch)

; For the state st0 (before splitting) and the replacement ch of a case (as
; from zqr-choose-state), a case of the or-split, over the original bound
; variables X of the call:
;
;   (:const term point extras): the case is the quantifier-free term; point
;   gives X (for the -suff/-necc theorem of the call);
;   (:call term sigma tau bound extras): the case is the call term, with
;   bound variables bound; sigma maps X to terms over bound, tau maps bound to
;   terms over X.
;
; Extras are those of st0 and of the case, mapped as for a replacement.

  (declare (xargs :mode :program))
  (let* ((bound-i (car (nth 1 ch)))
         (sigma-i (cdr (nth 1 ch)))
         (tau-i (nth 2 ch))
         (extras-i (nth 4 ch))
         (sigma0 (nth 2 st0))
         (tau0 (nth 3 st0)))
    (if (eq (car (nth 3 ch)) :const)
        (let* ((nil-i (zqr-nil-alist bound-i))
               (sig-i (pairlis$ (strip-cars sigma-i)
                                (acl2::sublis-var-lst nil-i
                                                      (strip-cdrs sigma-i))))
               (point (acl2::sublis-var-lst sig-i (strip-cdrs sigma0)))
               (extras (append (zqr-map-extras (nth 5 st0) nil sig-i)
                               (zqr-map-extras extras-i tau0 nil-i))))
          (list :const (nth 0 ch) point extras))
      (let* ((sigma (pairlis$ (strip-cars sigma0)
                              (acl2::sublis-var-lst sigma-i
                                                    (strip-cdrs sigma0))))
             (tau (pairlis$ bound-i
                            (acl2::sublis-var-lst
                             tau0
                             (sublis-var-to-terms bound-i tau-i))))
             (extras (append (zqr-map-extras (nth 5 st0) nil sigma-i)
                             (zqr-map-extras extras-i tau0 nil))))
        (list :call (nth 0 ch) sigma tau bound-i extras)))))

(defun zqr-free-conjuncts (conjuncts bound free)

; The conjuncts that do (free non-nil) or do not mention none of bound.

  (declare (xargs :mode :program))
  (cond ((endp conjuncts) nil)
        ((eq (not (intersectp-eq bound (acl2::all-vars (car conjuncts))))
             (not (not free)))
         (cons (car conjuncts)
               (zqr-free-conjuncts (cdr conjuncts) bound free)))
        (t (zqr-free-conjuncts (cdr conjuncts) bound free))))

(defun zqr-mini-split (kind bound tbody)

; Miniscoping (a law, used when nothing else gives a replacement): the
; conjuncts of an exists body, or of the hypothesis of a forall body, that
; do not mention the bound variables come out:
;   (exists X (and p q))           <->  (and p (exists X q)),
;   (forall X (implies (and p h) c)) <-> (implies p (forall X (implies h c))).
; Returns (p . body) with p the conjunction that comes out and body the rest,
; or nil.

  (declare (xargs :mode :program))
  (let* ((conjuncts (zqr-guard-conjuncts kind tbody))
         (out (zqr-free-conjuncts conjuncts bound t))
         (in (zqr-free-conjuncts conjuncts bound nil)))
    (and out
         in
         (cons (zqr-conjoin out)
               (if (eq kind 'exists)
                   (zqr-conjoin in)
                 `(if ,(zqr-conjoin in) ,(caddr tbody) 't))))))

(defun zqr-split-term (kind mini cases)

; The replacement for a split: for miniscoping (mini is (p . body)), p with
; the one case; else the or (exists) or and (forall) of the cases.

  (declare (xargs :mode :program))
  (cond (mini (if (eq kind 'exists)
                  `(if ,(car mini) ,(cadr (car cases)) 'nil)
                `(if ,(car mini) ,(cadr (car cases)) 't)))
        ((eq kind 'exists) (zqr-disjoin (strip-cadrs cases)))
        (t (zqr-conjoin (strip-cadrs cases)))))

;;; The planner.  For a call of a binder, plan-call rewrites what the binder
;;; binds over and returns the call to replace it with.  Inner binder calls
;;; in a body (whose arguments may mention the bound variables) are planned
;;; first, recursively, and replaced in the body before it is rewritten again.
;;; The results are only proposals: each replacement is proved later.
;;;
;;; Results:
;;;   nil                                    no change
;;;   (:none ...)                            no function matches
;;;   (new :quant sigma tau used)            for a quantifier
;;;   (new :set)                             for a set-builder

(defun zqr-rewrite-hint (key state)

; The value of key in the rewrite hints of gen-in (see zqr-simplify-set-event),
; which are in the state global zqr-rewrite-hints while gen-in works out its
; rule; nil otherwise.

  (declare (xargs :mode :program :stobjs state))
  (and (f-boundp-global 'zqr-rewrite-hints state)
       (cadr (assoc-keyword key (f-get-global 'zqr-rewrite-hints state)))))

(defun zqr-goal-rrec (hyps ens ctx state)

; The record of rewrite$ for hyps, as rewrite$ makes it (make-rrec), but with
; the enabled structure ens of the goal, so that rewriting uses the goal's
; theory.

  (declare (xargs :mode :program :stobjs state))
  (er-let* ((rrec (acl2::make-rrec hyps nil nil ctx (w state) state)))
    (value (acl2::change acl2::rewrite$-record rrec
                         :rcnst
                         (acl2::change acl2::rewrite-constant
                                       (acl2::access acl2::rewrite$-record rrec
                                                     :rcnst)
                                       :current-enabled-structure ens)))))

(defun zqr-rewrite-term (tbody hyps ctx state)
  (declare (xargs :mode :program :stobjs state))
  ; An error (for example, contradictory hypotheses, when the goal is about
  ; to be proved anyway) leaves the body as it is, without output.  In a
  ; hint, the goal's theory is used (zqr-goal-ens); in gen-in, its rewrite
  ; hints (zqr-rewrite-hint).
  (mv-let (erp val state)
    (with-output! :off (error)
      (if (and (f-boundp-global 'zqr-goal-ens state)
               (f-get-global 'zqr-goal-ens state))
          (er-let* ((rrec (zqr-goal-rrec hyps
                                         (f-get-global 'zqr-goal-ens state)
                                         ctx state)))
            (acl2::rewrite$ tbody
                            :equiv 'iff
                            :prove-forced-assumptions nil
                            :ctx ctx
                            :rrec rrec))
      (acl2::rewrite$ tbody
                      :hyps hyps
                      :equiv 'iff
                      :prove-forced-assumptions nil
                      :ctx ctx
                      :in-theory (zqr-rewrite-hint :in-theory state)
                      :expand (zqr-rewrite-hint :expand state)
                      :hands-off (zqr-rewrite-hint :hands-off state)
                      :restrict (zqr-rewrite-hint :restrict state)
                      :backchain-limit-rw (zqr-rewrite-hint :backchain-limit-rw
                                                            state)
                      :no-thanks (zqr-rewrite-hint :no-thanks state)
                      :nonlinearp (zqr-rewrite-hint :nonlinearp state)
                      :rw-cache-state (zqr-rewrite-hint :rw-cache-state
                                                        state))))
    (value (zqr-normalize (if erp tbody (car val))))))

(defun zqr-rewrite-body (tbody hyps ctx state)

; Tbody rewritten.  For an implication, the conclusion is then rewritten again
; assuming the hypothesis, for example to drop the conjuncts of the
; conclusion that the hypothesis gives.

  (declare (xargs :mode :program :stobjs state))
  (er-let* ((new (zqr-rewrite-term tbody hyps ctx state)))
    (case-match new
      (('if h c ''t)
       (er-let* ((c2 (zqr-rewrite-term c (append hyps (zqr-conjuncts h))
                                       ctx state)))
         (value (if (equal c2 c)
                    new
                  (zqr-normalize (list 'if h c2 acl2::*t*))))))
      (& (value new)))))

(defun zqr-hyp-p (prop hyps)
  (declare (xargs :mode :program))
  (or (member-equal (list prop) hyps)
      (member-equal `(force (,prop)) hyps)))

(defun zqr-split-equal (y term)

; Term with y: (equal y u) or (equal u y), y not in u: u, else nil.

  (declare (xargs :mode :program))
  (case-match term
    (('equal a b)
     (cond ((and (eq a y) (not (acl2::occur y b))) b)
           ((and (eq b y) (not (acl2::occur y a))) a)
           (t nil)))
    (& nil)))

(defun zqr-member-conjunct (y conjuncts)

; The set s of the first conjunct (in y s), y not in s.

  (declare (xargs :mode :program))
  (if (endp conjuncts)
      nil
    (let ((c (car conjuncts)))
      (if (and (consp c)
               (eq (car c) 'in)
               (eq (cadr c) y)
               (not (acl2::occur y (caddr c))))
          c
        (zqr-member-conjunct y (cdr conjuncts))))))

(mutual-recursion

 (defun zqr-plan-call (call hyps laws record avoid depth names ctx wrld state)
   (declare (xargs :mode :program :stobjs state))
   (if (zp depth)
       (value nil)
     (let ((info (zqr-info (car call) wrld)))
       (if info
           (zqr-plan-quant call info hyps laws record avoid depth names ctx
                           wrld state)
         (let ((sinfo (zqr-set-info (car call) wrld)))
           (cond ((null sinfo) (value nil))
                 ((eq (car sinfo) :zsub)
                  (zqr-plan-zsub call sinfo hyps laws record avoid depth names
                                 ctx wrld state))
                 (t (zqr-plan-zimg call sinfo hyps record avoid depth names
                                   ctx wrld state))))))))

 (defun zqr-plan-inner (body hyps laws record avoid depth names ctx wrld
                             state)

; Body with its binder calls replaced by their plans.

   (declare (xargs :mode :program :stobjs state))
   (let ((calls (zqr-calls-term body names nil)))
     (if (or (null calls) (zp depth))
         (value body)
       (er-let* ((alist (zqr-plan-calls-alist calls hyps laws record
                                              (union-eq
                                               (acl2::all-vars body) avoid)
                                              depth names ctx wrld state)))
         (value (if alist (zqr-replace body alist) body))))))

 (defun zqr-plan-calls-alist (calls hyps laws record avoid depth names ctx
                                    wrld state)
   (declare (xargs :mode :program :stobjs state))
   (if (endp calls)
       (value nil)
     (er-let* ((r (zqr-plan-call (car calls) hyps laws record avoid depth
                                 names ctx wrld state))
               (rest (zqr-plan-calls-alist (cdr calls) hyps laws record avoid
                                           depth names ctx wrld state)))
       (value (if (and r (not (eq (car r) :none)))
                  (acons (car calls) (car r) rest)
                rest)))))

 (defun zqr-simplify-body (tbody hyps laws record avoid depth names ctx wrld
                                 state)

; Rewrite, replace inner binder calls by their plans, and rewrite again if
; that changed something.

   (declare (xargs :mode :program :stobjs state))
   (er-let* ((new1 (zqr-rewrite-body tbody hyps ctx state))
             (new2 (zqr-plan-inner new1 hyps laws record avoid (1- depth)
                                   names ctx wrld state)))
     (if (equal new2 new1)
         (value new1)
       (zqr-rewrite-body new2 hyps ctx state))))

 (defun zqr-simplify (n kind bound tbody sigma tau extras laws hyps record
                        avoid depth names ctx wrld state)

; Returns (mv erp states state): the states (bound tbody sigma tau laws-used
; extras) after each round of rewriting and a law, the last one first.
; Extras (see zqr-law-step) are kept with :def calls over the original bound
; variables and :thm calls over the current ones.

   (declare (xargs :mode :program :stobjs state))
   (er-let* ((new (zqr-simplify-body tbody hyps laws record avoid depth names
                                     ctx wrld state)))
     (let ((step (and laws
                      (not (zp n))
                      bound
                      (zqr-law-step kind bound new (union-eq bound avoid) laws
                                    wrld)))
           (this (list bound new sigma tau nil extras)))
       (if (null step)
           (value (list this))
         (er-let* ((r (zqr-simplify
                       (1- n) kind (nth 1 step) (nth 2 step)
                       (zqr-subst-compose sigma (nth 3 step))
                       (zqr-subst-compose (nth 4 step) tau)
                       (append (zqr-map-extras extras nil (nth 3 step))
                               (zqr-map-extras (nth 5 step) tau nil))
                       laws hyps record (union-eq (nth 1 step) avoid) depth
                       names ctx wrld state)))
           (value (append (zqr-add-used (car step) r) (list this))))))))

 (defun zqr-plan-quant (call info hyps laws record avoid depth names ctx wrld
                             state)
   (declare (xargs :mode :program :stobjs state))
   (let* ((formals (nth 0 info))
          (kind (nth 1 info))
          (bound (nth 2 info))
          (tbody (nth 3 info))
          (avoid (union-eq (acl2::all-vars call) avoid))
          (ren (zq-fresh-vars bound avoid))
          (fresh (strip-cdrs ren))
          (body (acl2::sublis-var (append ren (pairlis$ formals (cdr call)))
                                  tbody)))
     (if (not (zqr-boolean-p tbody (acl2::ens state) wrld))
         (value nil)
     (er-let* ((states (zqr-simplify 8 kind fresh body
                                     (zqr-identity fresh) (zqr-identity fresh)
                                     nil laws hyps record
                                     (union-eq fresh avoid) depth names ctx
                                     wrld state)))
       (let ((ch (zqr-choose-state states kind call (acl2::ens state) wrld))
             (last (car states)))
         (cond
          ((and ch (not (eq ch :same)))
           (value (list* (car ch) :quant (cdr ch))))
          (t
           ; No better function (or only call itself): try miniscoping, else
           ; splitting over a disjunction.
           (er-let* ((mini (value (and laws
                                       (zqr-mini-split kind (nth 0 last)
                                                       (nth 1 last)))))
                     (cases (if laws
                                (zqr-plan-or-cases
                                 (if mini
                                     (list (cdr mini))
                                   (zqr-or-split-bodies kind (nth 1 last)))
                                 last kind laws hyps record
                                 (union-eq (nth 0 last) avoid) depth names ctx
                                 wrld state)
                              (value nil))))
             (if (and cases
                      (not (member-eq nil cases))
                      (zqr-boolean-p (zqr-split-term kind mini cases)
                                     (acl2::ens state) wrld))
                 (value (list (zqr-split-term kind mini cases)
                              :quant-or cases fresh))
               (if (eq ch :same)
                   ; Unchanged.  For zqr-cross only (it is not reported): two
                   ; such calls may still be the same up to the order of
                   ; conjuncts and arguments.
                   (value (list :none (list kind (nth 0 last) (nth 1 last))
                                fresh (nth 2 last) (nth 3 last) :same))
               (let ((state (if record
                                (zqr-note-missing
                                 (zqr-quant-formula kind (nth 0 last)
                                                    (nth 1 last) wrld)
                                 state)
                              state)))
                 (value (list :none (list kind (nth 0 last) (nth 1 last))
                              fresh (nth 2 last) (nth 3 last))))))))))))))

 (defun zqr-plan-or-cases (bodies st0 kind laws hyps record avoid depth names
                                  ctx wrld state)

; The cases of an or-split (see zqr-or-case), nil for a case with no
; replacement (which is reported, if record).

   (declare (xargs :mode :program :stobjs state))
   (if (endp bodies)
       (value nil)
     (er-let* ((states (zqr-simplify 8 kind (nth 0 st0) (car bodies)
                                     (zqr-identity (nth 0 st0))
                                     (zqr-identity (nth 0 st0))
                                     nil laws hyps record avoid depth names
                                     ctx wrld state))
               (rest (zqr-plan-or-cases (cdr bodies) st0 kind laws hyps record
                                        avoid depth names ctx wrld state)))
       (let* ((ch (zqr-choose-state states kind nil (acl2::ens state) wrld))
              (last (car states))
              (state (if (and (null ch) record)
                         (zqr-note-missing
                          (zqr-quant-formula kind (nth 0 last) (nth 1 last)
                                             wrld)
                          state)
                       state)))
         (value (cons (and ch (zqr-or-case st0 ch)) rest))))))

 (defun zqr-plan-zsub (call sinfo hyps laws record avoid depth names ctx wrld
                            state)

; The membership condition (and (in y s) u) is simplified over a fresh y and
; split again into a set and a condition.

   (declare (xargs :mode :program :stobjs state))
   (let* ((formals (nth 1 sinfo))
          (x (nth 2 sinfo))
          (avoid (union-eq (acl2::all-vars call) avoid))
          (y (zq-fresh-var x avoid 0))
          (alist (acons x y (pairlis$ formals (cdr call))))
          (body `(if (in ,y ,(acl2::sublis-var alist (nth 3 sinfo)))
                     ,(acl2::sublis-var alist (nth 4 sinfo))
                   'nil)))
     (er-let* ((new (zqr-simplify-body body hyps laws record (cons y avoid)
                                       depth names ctx wrld state)))
       (let* ((conjuncts (zqr-conjuncts new))
              (mem (zqr-member-conjunct y conjuncts)))
         (if (null mem)
             (value nil)
           (let* ((ts (caddr mem))
                  (tu (zqr-normalize
                       (zqr-conjoin (remove1-equal mem conjuncts))))
                  (found (zqr-find-set :zsub y ts tu wrld)))
             (cond
              ((equal found call) (value nil))
              ((null found)
               (let ((state (if record
                                (zqr-note-missing
                                 (list 'zsub y (zqr-untranslate ts wrld)
                                       (zqr-untranslate tu wrld))
                                 state)
                              state)))
                 (value (list :none))))
              ((not (zqr-hyp-p (zqr-prop-name (car found)) hyps))
               (let ((state (zqr-note-prop (zqr-prop-name (car found))
                                           state)))
                 (value nil)))
              (t (value (list found :set))))))))))

 (defun zqr-plan-zimg (call sinfo hyps record avoid depth names ctx wrld
                            state)

; The exists of the image, (exists x (and (in x a) (equal y term))) over a
; fresh y, is planned without the laws (which would change its shape), and
; its replacement, if it is the exists of another image, gives the new
; image.

   (declare (xargs :mode :program :stobjs state))
   (let* ((x (nth 2 sinfo))
          (avoid (union-eq (acl2::all-vars call) avoid))
          (y (zq-fresh-var (zimg-y x (nth 1 sinfo)) avoid 0))
          (efn (zimg-exists-name (car call)))
          (qcall (list* efn y (cdr call)))
          (qinfo (zqr-info efn wrld)))
     (if (null qinfo)
         (value nil)
       (er-let* ((r (zqr-plan-quant qcall qinfo hyps nil nil (cons y avoid)
                                    depth names ctx wrld state)))
         (cond
          ((null r) (value nil))
          ((and (eq (car r) :none) (eq (nth 6 r) :same)) (value nil))
          ((eq (car r) :none)
           ; (:none (exists (x2) body) ...): report it as an image if it is
           ; one.
           (let* ((f (cadr r))
                  (xv (car (nth 1 f)))
                  (conjuncts (zqr-conjuncts (nth 2 f)))
                  (mem (and (null (cdr (nth 1 f)))
                            (eql (len conjuncts) 2)
                            (zqr-member-conjunct xv conjuncts)))
                  (tt (and mem
                           (zqr-split-equal y (car (remove1-equal
                                                    mem conjuncts)))))
                  (state (if (and tt record
                                  (not (acl2::occur y (caddr mem))))
                             (zqr-note-missing
                              (list 'zimg xv
                                    (zqr-untranslate (caddr mem) wrld)
                                    (zqr-untranslate tt wrld))
                              state)
                           state)))
             (value (list :none))))
          (t
           (let* ((new (car r))
                  (img (and (consp new)
                            (symbolp (car new))
                            (eq (cadr new) y)
                            (not (acl2::occur y (cddr new)))
                            (zqr-zimg-of-exists (car new)
                                                (table-alist 'zfc-table
                                                             wrld))))
                  (found (and img (cons img (cddr new)))))
             (cond
              ((or (null found) (equal found call)) (value nil))
              ((not (zqr-hyp-p (zqr-prop-name img) hyps))
               (let ((state (zqr-note-prop (zqr-prop-name img)
                                           state)))
                 (value nil)))
              (t (value (list found :set))))))))))))

;;; Two calls in the clause whose rewritten quantifier formulas are the same,
;;; with no function for that formula: the first becomes the second.

(defun zqr-same-conjuncts (xs ys)

; Xs and ys are the same lists up to order.

  (declare (xargs :mode :program))
  (cond ((endp xs) (endp ys))
        ((member-equal (car xs) ys)
         (zqr-same-conjuncts (cdr xs) (remove1-equal (car xs) ys)))
        (t nil)))

(defun zqr-same-body (b1 b2)

; Equal normalized bodies, up to the order of conjuncts (of a conjunction,
; or of the hypothesis of an implication).

  (declare (xargs :mode :program))
  (or (equal b1 b2)
      (case-match b1
        (('if h1 p1 ''t)
         (case-match b2
           (('if h2 p2 ''t)
            (and (equal p1 p2)
                 (zqr-same-conjuncts (zqr-conjuncts h1) (zqr-conjuncts h2))))
           (& nil)))
        (('if & & ''nil)
         (zqr-same-conjuncts (zqr-conjuncts b1) (zqr-conjuncts b2)))
        (& nil))))

(defun zqr-same-formula (f1 f2)
  (declare (xargs :mode :program))
  (and (eq (nth 0 f1) (nth 0 f2))
       (eql (len (nth 1 f1)) (len (nth 1 f2)))
       (zqr-same-body (nth 2 f1)
                      (zqr-normalize
                       (acl2::sublis-var (pairlis$ (nth 1 f2) (nth 1 f1))
                                         (nth 2 f2))))))

(defun zqr-cross-pair (n1 n2)

; The pair (call1 call2 :quant sigma tau used) for replacing call1 by call2,
; where n1 and n2 are (call formula fresh sigma tau).

  (declare (xargs :mode :program))
  (let* ((y1 (nth 1 (nth 1 n1)))
         (y2 (nth 1 (nth 1 n2)))
         (x2 (nth 2 n2))
         (sigma1 (nth 3 n1))
         (tau1 (nth 4 n1))
         (sigma2 (nth 3 n2))
         (tau2 (nth 4 n2))
         (sigma (pairlis$ (strip-cars sigma1)
                          (acl2::sublis-var-lst
                           (pairlis$ y1 (sublis-var-to-terms y2 tau2))
                           (strip-cdrs sigma1))))
         (tau (pairlis$ (strip-cars sigma2)
                        (acl2::sublis-var-lst
                         (pairlis$ y2 (sublis-var-to-terms y1 tau1))
                         (strip-cdrs sigma2)))))
    (list (nth 0 n1) (nth 0 n2) :quant (cons x2 sigma) tau '(:cross))))

(defun zqr-cross-1 (n1 nones sources)
  (declare (xargs :mode :program))
  (cond ((endp nones) nil)
        ((and (not (equal (nth 0 n1) (nth 0 (car nones))))
              (not (member-equal (nth 0 (car nones)) sources))
              (zqr-same-formula (nth 1 n1) (nth 1 (car nones))))
         (zqr-cross-pair n1 (car nones)))
        (t (zqr-cross-1 n1 (cdr nones) sources))))

(defun zqr-cross (nones all sources targets)

; Returns pairs.  Sources are the calls already replaced, and targets the
; calls they are replaced by, which stay.

  (declare (xargs :mode :program))
  (if (endp nones)
      nil
    (let* ((n1 (car nones))
           (pair (and (not (member-equal (nth 0 n1) targets))
                      (zqr-cross-1 n1 all sources)))
           (rest (zqr-cross (cdr nones) all
                            (if pair (cons (nth 0 n1) sources) sources)
                            (if pair (cons (nth 1 pair) targets) targets))))
      (if pair (cons pair rest) rest))))

;;; Planning the calls of a clause.

(defun zqr-occurs-any (olds term)
  (declare (xargs :mode :program))
  (and (consp olds)
       (or (acl2::occur (car olds) term)
           (zqr-occurs-any (cdr olds) term))))

(defun zqr-cross-ok (cross olds)

; Drop a cross pair whose calls contain a call that is replaced otherwise:
; that replacement may make the two calls the same anyway, and both together
; could swap them.

  (declare (xargs :mode :program))
  (cond ((endp cross) nil)
        ((or (zqr-occurs-any olds (nth 0 (car cross)))
             (zqr-occurs-any olds (nth 1 (car cross))))
         (zqr-cross-ok (cdr cross) olds))
        (t (cons (car cross) (zqr-cross-ok (cdr cross) olds)))))

(defun zqr-plan-clause (calls clause laws seen record depth names ctx wrld
                               state)

; Returns (mv erp (pairs . nones) state): pairs (call new . just) to
; substitute, and (call formula fresh sigma tau) for quantifier calls with no
; function.

  (declare (xargs :mode :program :stobjs state))
  (cond
   ((endp calls) (value (cons nil nil)))
   ((member-equal (car calls) seen)
    (zqr-plan-clause (cdr calls) clause laws seen record depth names ctx
                     wrld state))
   (t
    (er-let* ((r (zqr-plan-call (car calls) (zqr-hyps (car calls) clause)
                                laws record (acl2::all-vars1-lst clause nil)
                                depth
                                names ctx wrld state))
              (rest (zqr-plan-clause (cdr calls) clause laws seen record depth
                                     names ctx wrld state)))
      (cond ((null r) (value rest))
            ((eq (car r) :none)
             (value (if (cdr r)
                        (cons (car rest)
                              (cons (cons (car calls) (cdr r)) (cdr rest)))
                      rest)))
            (t (value (cons (cons (cons (car calls) r) (car rest))
                            (cdr rest)))))))))

(defun zqr-occurs-in-other (call pairs)
  (declare (xargs :mode :program))
  (cond ((endp pairs) nil)
        ((and (not (equal call (car (car pairs))))
              (acl2::occur call (car (car pairs))))
         t)
        (t (zqr-occurs-in-other call (cdr pairs)))))

(defun zqr-outermost-pairs (pairs all)

; Drop a pair whose call occurs inside the call of another pair: it is
; replaced along with that call, or planned again later.

  (declare (xargs :mode :program))
  (cond ((endp pairs) nil)
        ((zqr-occurs-in-other (car (car pairs)) all)
         (zqr-outermost-pairs (cdr pairs) all))
        (t (cons (car pairs) (zqr-outermost-pairs (cdr pairs) all)))))

;;; Justification of (equal call new).

(defun zqr-instance (info call terms)
  (declare (xargs :mode :program))
  `(:instance ,(nth 4 info)
              ,@(pairlis$ (nth 0 info) (pairlis$ (cdr call) nil))
              ,@(pairlis$ (nth 2 info) (pairlis$ terms nil))))

(defun zqr-def (info call)
  (declare (xargs :mode :program))
  `(:instance ,(car call)
              ,@(pairlis$ (nth 0 info) (pairlis$ (cdr call) nil))))

(defun zqr-extra-uses (extras w-alist w2-alist wrld)

; The instances for the extras of the laws (see zqr-law-step), at the
; witnesses, and the witness terms they bring, as (uses . terms).

  (declare (xargs :mode :program))
  (if (endp extras)
      (cons nil nil)
    (let* ((e (car extras))
           (rest (zqr-extra-uses (cdr extras) w-alist w2-alist wrld)))
      (if (eq (car e) :def)
          (let* ((d (acl2::sublis-var w-alist (cadr e)))
                 (dinfo (zqr-info (car d) wrld)))
            (cons (cons (zqr-def dinfo d) (car rest))
                  (cons (cons (nth 5 dinfo) (cdr d)) (cdr rest))))
        (let* ((d (acl2::sublis-var w2-alist (cadr e)))
               (dinfo (zqr-info (car d) wrld)))
          (cons (cons (zqr-instance dinfo d
                                    (acl2::sublis-var-lst w2-alist (caddr e)))
                      (car rest))
                (cdr rest)))))))

(defun zqr-or-case-uses (cases info call x-alist wrld)

; For the cases of an or-split (see zqr-or-case): for a :const case, the
; -suff/-necc theorem of call at its point; for a :call case, its
; definition, the theorem of call at sigma of the case's witness, and the
; theorem of the case at tau of the witness of call; and the extras.  As
; (uses . generalize-terms).

  (declare (xargs :mode :program))
  (if (endp cases)
      (cons nil nil)
    (let* ((c (car cases))
           (rest (zqr-or-case-uses (cdr cases) info call x-alist wrld)))
      (if (eq (car c) :const)
          (let ((ex (zqr-extra-uses (nth 3 c) x-alist nil wrld)))
            (cons (cons (zqr-instance info call (nth 2 c))
                        (append (car ex) (car rest)))
                  (append (cdr ex) (cdr rest))))
        (let* ((ci (nth 1 c))
               (info-i (zqr-info (car ci) wrld))
               (wi-alist (pairlis$ (nth 4 c) (zqr-witnesses info-i ci)))
               (sig-wi (acl2::sublis-var-lst wi-alist (strip-cdrs (nth 2 c))))
               (tau-w (acl2::sublis-var-lst x-alist (strip-cdrs (nth 3 c))))
               (ex (zqr-extra-uses (nth 5 c) x-alist wi-alist wrld)))
          (cons (list* (zqr-def info-i ci)
                       (zqr-instance info call sig-wi)
                       (zqr-instance info-i ci tau-w)
                       (append (car ex) (car rest)))
                (list* ci (cons (nth 5 info-i) (cdr ci))
                       (append (cdr ex) (cdr rest)))))))))

(defun zqr-goal-theory (ens wrld)

; The runes enabled in ens, the goal's enabled structure, as a quoted theory.  An :in-theory hint
; such as (disable ...) is relative to the world's theory, not the goal's (see
; :DOC hints), so it would undo the goal's own :in-theory.

  (declare (xargs :mode :program))
  (list 'quote
        (acl2::loop$ for r in (acl2::universal-theory-fn :here wrld)
                     when (acl2::enabled-runep r ens wrld)
                     collect r)))

(defun zqr-justification (pair ens wrld)

; Returns (mv hint-keywords generalize-terms) for the goal
; (implies (not (equal call new)) clause).  Ens is the goal's enabled
; structure: the justification is proved in the goal's theory.

  (declare (xargs :mode :program))
  (let* ((call (nth 0 pair))
         (new (nth 1 pair))
         (kind (nth 2 pair))
         (theory (zqr-goal-theory ens wrld)))
    (cond
     ((eq kind :set)
      ; Extensionality, and subset in both directions at its witnesses.
      (mv `(:use ((:instance extensionality (x ,call) (y ,new))
                  (:instance subset (x ,call) (y ,new))
                  (:instance subset (x ,new) (y ,call)))
            :in-theory ,theory)
          `((subset ,call ,new) (subset ,new ,call)
            (subset-witness ,call ,new) (subset-witness ,new ,call))))
     ((eq kind :quant-or)
      ; Pair is (call new :quant-or cases fresh): the definition of call, and
      ; its -suff/-necc theorem at the point of each case.
      (let* ((info (zqr-info (car call) wrld))
             (x-alist (pairlis$ (nth 4 pair) (zqr-witnesses info call)))
             (ex (zqr-or-case-uses (nth 3 pair) info call x-alist wrld)))
        (mv `(:use (,(zqr-def info call) ,@(car ex))
              :in-theory ,theory)
            (list* call (cons (nth 5 info) (cdr call)) (cdr ex)))))
     (t
      (let* ((sigma (nth 3 pair))
             (tau (nth 4 pair))
             (used (nth 5 pair))
             (extras (nth 6 pair))
             (info (zqr-info (car call) wrld))
             (w (zqr-witnesses info call))
             (wcall (cons (nth 5 info) (cdr call)))
             (w-alist (pairlis$ (strip-cars (cdr sigma)) w)))
        (if (eq (car used) :const)
            ; New has no bound variables: the body at the witness is new,
            ; and the -suff/-necc theorem at any point (sigma) gives the
            ; converse.
            (let* ((nil-alist (zqr-nil-alist (car sigma)))
                   (terms (acl2::sublis-var-lst nil-alist
                                                (strip-cdrs (cdr sigma))))
                   (ex (zqr-extra-uses extras w-alist nil-alist wrld)))
              (mv `(:use (,(zqr-def info call)
                          ,(zqr-instance info call terms)
                          ,@(car ex))
                    :in-theory ,theory)
                  (list* call wcall (cdr ex))))
          (let* ((bound2 (car sigma))
                 (sigma (cdr sigma))
                 (info2 (zqr-info (car new) wrld))
                 (w2 (zqr-witnesses info2 new))
                 (wcall2 (cons (nth 5 info2) (cdr new)))
                 ; old at sigma(w2), new at tau(w)
                 (w2-alist (pairlis$ bound2 w2))
                 (sig-w2 (acl2::sublis-var-lst w2-alist (strip-cdrs sigma)))
                 (tau-w (acl2::sublis-var-lst
                         w-alist
                         (sublis-var-to-terms bound2 tau)))
                 (ex (zqr-extra-uses extras w-alist w2-alist wrld)))
            ; By cases on call: each case needs one -suff/-necc instance, of
            ; new with call true for exists (of call for forall), and the
            ; other with call false.  Both definitions are in both cases:
            ; they are equalities, which do not split the goal, and they keep
            ; call and new boolean once the goal is generalized.
            (let* ((def-call (zqr-def info call))
                   (def-new (zqr-def info2 new))
                   (inst-call (zqr-instance info call sig-w2))
                   (inst-new (zqr-instance info2 new tau-w))
                   (existsp (eq (nth 1 info) 'exists))
                   (pos (list* def-call def-new
                               (if existsp inst-new inst-call) (car ex)))
                   (neg (list* def-call def-new
                               (if existsp inst-call inst-new) (car ex))))
              (mv `(:directions (,call ,pos . ,neg)
                    :in-theory ,theory)
                  (list* call new wcall wcall2 (cdr ex)))))))))))

;;; The computed hint.
;;;
;;; At a stable goal it plans the binder calls of the clause and replaces
;;; them with the verified clause processor equality-substitute-clause, which
;;; adds a justification goal (implies (not (equal call new)) clause) for
;;; each.  On a justification goal (recognized by its first literal) it gives
;;; the :use hint above, and on the goal that produces it generalizes the
;;; calls and witnesses to fresh variables with the verified clause processor
;;; generalize-termlist-cp.  The hint stays active below, with depth one
;;; less, so the inner calls of a nested quantifier or set-builder (which
;;; appear in the justification goal at the witnesses) are rewritten and
;;; justified in turn.

(defconst *zqr-depth* 6)

(defun zqr-find-pending (lit pending)
  (declare (xargs :mode :program))
  (cond ((endp pending) nil)
        ((equal lit `(equal ,(nth 0 (car pending)) ,(nth 1 (car pending))))
         (car pending))
        (t (zqr-find-pending lit (cdr pending)))))

(defun zqr-pairs-to-alist (pairs)
  (declare (xargs :mode :program))
  (if (endp pairs)
      nil
    (acons (nth 0 (car pairs)) (nth 1 (car pairs))
           (zqr-pairs-to-alist (cdr pairs)))))

(defconst *zqr-rounds* 8)

(defun zqr-log-entry (pair)

; What the log records for a replacement: its kind and the laws used.

  (declare (xargs :mode :program))
  (case (nth 2 pair)
    (:quant (list :quant (nth 5 pair)))
    (:quant-or (list :quant-or))
    (t (list (nth 2 pair)))))

(defun zqr-log-entries (pairs)
  (declare (xargs :mode :program))
  (if (endp pairs)
      nil
    (cons (zqr-log-entry (car pairs)) (zqr-log-entries (cdr pairs)))))

(defun zqr-computed (mode laws pspv pending seen depth rounds clause stable
                          world ctx state)

; Pspv is the goal's: the rewriting inside quantifiers uses its theory (see
; zqr-rewrite-body).  Mode is :main (plan at stable goals), :eager (plan now, once, then :main),
; (:beta . terms) or (:gen . terms) (the steps of a justification goal).
;
; Termination: depth bounds the nesting of justification goals, and rounds
; the number of replacements along a branch of goals at one depth (each
; justification goal starts again with *zqr-rounds*).  Seen has the
; replacements made in the branch, which are not planned again (so a call
; cannot come back by a cycle of replacements), and in a justification goal
; also the call being justified, which the goal still contains (in its copy of
; the original clause).  A replaced call that ACL2 brings back in the top
; goal (for example by expanding a definition) is planned again; in a
; justification goal, replaced calls are in seen too (planning them again
; there costs time and was not needed).  Only the goals at the top depth report formulas with no
; function: those of justification goals mention witness variables (zqw0,
; ...) and are of no use to define.

  (declare (xargs :mode :program :stobjs state))
  (cond
   ((and (consp mode) (eq (car mode) :dir))
    ; Mode is (:dir (call pos . neg) . gen): a case of a justification goal,
    ; with call as a hypothesis (uses pos) or its negation (uses neg).
    (let* ((dirs (cadr mode))
           (call (car dirs))
           (uses (cond ((member-equal `(not ,call) clause) (cadr dirs))
                       ((member-equal call clause) (cddr dirs))
                       (t (append (cadr dirs) (cddr dirs))))))
      (value `(:computed-hint-replacement
               ((zqr-computed '(:beta . ,(cddr mode)) ',laws pspv nil ',seen
                              ',depth ',rounds clause
                              stable-under-simplificationp world ctx state))
               :use ,uses))))
   ((and (consp mode) (eq (car mode) :beta))
    (value `(:computed-hint-replacement
             ((zqr-computed '(:gen . ,(cdr mode)) ',laws pspv nil ',seen ',depth
                            ',rounds clause stable-under-simplificationp world
                            ctx state))
             :clause-processor (zqr-beta-cp clause))))
   ((and (consp mode) (eq (car mode) :gen))
    (value `(:computed-hint-replacement
             ((zqr-computed :eager ',laws pspv nil ',seen ',depth ',rounds clause
                            stable-under-simplificationp world ctx state))
             :clause-processor
             (acl2::generalize-termlist-cp clause '(,(cdr mode) zqw)))))
   ((zqr-find-pending (car clause) pending)
    (mv-let (kw gen)
      (zqr-justification (zqr-find-pending (car clause) pending)
                         (acl2::access acl2::rewrite-constant
                                       (acl2::access acl2::prove-spec-var pspv
                                                     :rewrite-constant)
                                       :current-enabled-structure)
                         world)
      (let ((seen2 (list* (nth 0 (zqr-find-pending (car clause) pending))
                          (nth 1 (zqr-find-pending (car clause) pending))
                          seen))
            (dirs (cadr (assoc-keyword :directions kw))))
        (value
         (if dirs
             ; Split on the call first; mode :dir gives each case its uses.
             `(:computed-hint-replacement
               ((zqr-computed '(:dir ,dirs . ,gen) ',laws pspv nil ',seen2
                              ',(1- depth) *zqr-rounds* clause
                              stable-under-simplificationp world ctx state))
               :cases (,(car dirs))
               :in-theory ,(cadr (assoc-keyword :in-theory kw)))
           `(:computed-hint-replacement
             ((zqr-computed '(:beta . ,gen) ',laws pspv nil ',seen2
                            ',(1- depth)
                            *zqr-rounds* clause stable-under-simplificationp
                            world ctx state))
             ,@kw))))))
   ((or (zp depth) (zp rounds)) (value nil))
   ((and (not stable) (not (eq mode :eager))) (value nil))
   (t
    (let ((names (zqr-binder-names world)))
      (er-let* ((r (state-global-let*
                    ((zqr-goal-ens
                      (acl2::access acl2::rewrite-constant
                                    (acl2::access acl2::prove-spec-var pspv
                                                  :rewrite-constant)
                                    :current-enabled-structure)))
                    (zqr-plan-clause (zqr-calls-lst clause names nil) clause
                                     laws seen (eql depth *zqr-depth*) depth
                                     names ctx world state))))
        (let* ((pairs (append (car r)
                              (zqr-cross-ok (zqr-cross (cdr r) (cdr r) nil nil)
                                            (strip-cars (car r)))))
               (pairs (zqr-outermost-pairs pairs pairs))
               (state (if pairs
                          (f-put-global 'zqr-log
                                        (append (zqr-global 'zqr-log state)
                                                (zqr-log-entries pairs))
                                        state)
                        state)))
          (value
           (cond
            (pairs
             `(:computed-hint-replacement
               ((zqr-computed :main ',laws pspv ',pairs
                              ',(append (strip-cadrs pairs)
                                        (and (< depth *zqr-depth*)
                                             (strip-cars pairs))
                                        seen)
                              ',depth ',(1- rounds) clause
                              stable-under-simplificationp world ctx state))
               :clause-processor
               (acl2::equality-substitute-clause
                clause ',(zqr-pairs-to-alist pairs) state)))
            ((eq mode :eager)
             ; Nothing to replace now: continue as :main.
             `(:computed-hint-replacement
               ((zqr-computed :main ',laws pspv nil ',seen ',depth ',rounds clause
                              stable-under-simplificationp world ctx state))
               :no-op t))
            (t nil)))))))))

(defconst *zqr-laws* '(:one-point :pair-split :merge))

(defmacro quant-rewrite (&key (laws 't))

; (quant-rewrite) in a list of hints rewrites inside quantifiers and
; set-builders, with the laws, in the theory of the goal; (quant-rewrite :laws
; nil) rewrites pointwise only.  It needs quant mode.

  `(if (quant-mode-p world)
       (zqr-computed :main ,(if laws '*zqr-laws* nil) pspv nil nil
                     *zqr-depth*
                     *zqr-rounds* clause stable-under-simplificationp world ctx
                     state)
     (quant-mode-off-error 'quant-rewrite ctx state)))

(defmacro zq-quant-rewrite-all (&key (laws 't))

; The quant-rewrite hint of proofs that tools generate: it works whether
; quant mode is on or not.

  `(zqr-computed :main ,(if laws '*zqr-laws* nil) pspv nil nil
                 *zqr-depth*
                 *zqr-rounds* clause stable-under-simplificationp world ctx
                 state))

;;; The skolemize hint.  (skolemize), in a list of hints, unfolds the
;;; quantifiers of a stable goal that unfold without choosing a term: a
;;; forall that is the conclusion (a positive literal) and an exists that is a
;;; hypothesis (a negated literal).  Each becomes its body at its Skolem
;;; witness, by :expand of its definition: introduction of the forall and
;;; elimination of the exists.  The witness terms are then generalized to
;;; fresh variables (sk0, sk1, ...), so that an equation about one can be
;;; substituted.  The other two directions, using a forall and proving an
;;; exists, need terms: see witness.  The hint stays in effect for the
;;; subgoals, since unfolding may expose more quantifiers (subset inside
;;; transitive, say); a call is expanded once.

(defun zq-skolemize-calls (clause alist done)

; The calls in clause that skolemize unfolds, not in done.

  (declare (xargs :mode :program))
  (if (endp clause)
      nil
    (let* ((lit (car clause))
           (neg (and (consp lit) (eq (car lit) 'not)))
           (call (if neg (cadr lit) lit))
           (info (and (consp call)
                      (symbolp (car call))
                      (zq-quant-info-1 (car call) alist)))
           (rest (zq-skolemize-calls (cdr clause) alist done)))
      (if (and info
               (eq (nth 1 info) (if neg 'exists 'forall))
               (not (member-equal call done))
               (not (member-equal call rest)))
          (cons call rest)
        rest))))

(defun zq-witness-calls (calls alist)

; The witness terms (name-witness . args) of the quantifier calls that
; skolemize expanded.  Only these are generalized: other Skolem functions,
; such as name$type of a type that is a set, are objects of the theory.

  (declare (xargs :mode :program))
  (if (endp calls)
      nil
    (let ((entry (zqr-entry (car (car calls)) alist)))
      (if entry
          (cons (cons (zq-witness-name (car (car calls)) (nth 6 entry))
                      (cdr (car calls)))
                (zq-witness-calls (cdr calls) alist))
        (zq-witness-calls (cdr calls) alist)))))

(mutual-recursion
 (defun zq-witness-terms (x wcalls acc)

; The terms in x that are one of the witness terms wcalls, or a component
; (mv-nth k w) of one, for several bound variables.

   (declare (xargs :mode :program))
   (cond ((or (atom x) (eq (car x) 'quote)) acc)
         ((and (member-eq (car x) '(mv-nth acl2::val))
               (consp (cdr x))
               (consp (cddr x))
               (member-equal (caddr x) wcalls))
          (if (member-equal x acc) acc (cons x acc)))
         ((member-equal x wcalls)
          (if (member-equal x acc) acc (cons x acc)))
         (t (zq-witness-terms-lst (cdr x) wcalls acc))))
 (defun zq-witness-terms-lst (x wcalls acc)
   (declare (xargs :mode :program))
   (if (endp x)
       acc
     (zq-witness-terms-lst (cdr x) wcalls
                           (zq-witness-terms (car x) wcalls acc)))))

(defun zq-skolemize-computed (done clause stable world)
  (declare (xargs :mode :program))
  (let* ((alist (table-alist 'zq-table world))
         (terms (zq-witness-terms-lst clause (zq-witness-calls done alist)
                                      nil)))
    (cond
     (terms
      ; Generalize the witness terms first.
      `(:computed-hint-replacement
        ((zq-skolemize-computed ',done clause stable-under-simplificationp
                                world))
        :clause-processor (acl2::generalize-termlist-cp clause
                                                        '(,terms sk))))
     ((not stable) nil)
     (t (let ((calls (zq-skolemize-calls clause alist done)))
          (and calls
               `(:computed-hint-replacement
                 ((zq-skolemize-computed ',(append calls done) clause
                                         stable-under-simplificationp world))
                 :expand ,calls)))))))

(defmacro skolemize ()

; Needs quant mode.

  '(if (quant-mode-p world)
       (value (zq-skolemize-computed nil clause stable-under-simplificationp
                                     world))
     (quant-mode-off-error 'skolemize ctx state)))

(defmacro zq-skolemize-all ()

; The skolemize hint of proofs that tools generate: it works whether quant
; mode is on or not.

  '(zq-skolemize-computed nil clause stable-under-simplificationp world))

;;; The have hint.  (have f1 ... fn), in a list of hints, adds the terms f1,
;;; ..., fn to the goal in that order, each proved with the earlier ones
;;; assumed: a fact a rule needs to bind a free variable, for example.  For
;;; each fact f the goal is split on the literal (have-fact (hide f)), which
;;; the rewriter leaves alone:
;;;   - in the branch that proves f, the literal is expanded to f, which is
;;;     then proved like any goal (the other hints apply);
;;;   - the branch that assumes f goes on at once to the split on the next
;;;     fact, so the goal is not simplified once for each fact.  Once all
;;;     facts are split on, they enter the goal, and the branch that proves a
;;;     later fact gets the earlier ones in the same way.
;;; A fact enters the goal twice: as f, which is rewritten into hypotheses
;;; (and may be dropped if the theory proves it), and as (hide f), which the
;;; rewriter neither rewrites nor drops.  Hide-forward puts f from (hide f)
;;; in the context, where rules find it as written (free variables
;;; included), and witness sees the calls in it.
;;; A fact waits until its variables are in the goal, as a witness does; the
;;; facts split on before it then enter the goal first.
;;; Hide-forward is disabled, and enabled by the hint in the goal's theory
;;; where facts enter: ACL2 uses hide itself (for example for equalities it
;;; has used), and those must stay hidden elsewhere.

(defun have-fact (x)
  (declare (xargs :guard t))
  x)

(in-theory (disable have-fact))

(defthm hide-forward
  (implies (hide x) x)
  :hints (("Goal" :expand ((hide x))))
  :rule-classes ((:forward-chaining :trigger-terms ((hide x)))))

(in-theory (disable hide-forward))

(defthm have-fact-hide-to-hide
  (implies (have-fact (hide x)) (hide x))
  :hints (("Goal" :in-theory (enable have-fact)))
  :rule-classes nil)

(defthm have-fact-hide-plain
  (implies (have-fact (hide x)) x)
  :hints (("Goal" :expand ((hide x)) :in-theory (enable have-fact)))
  :rule-classes nil)

(defun have-elab-facts (facts ctx wrld state)

; The facts translated, their quantifiers and set-builders replaced by the
; functions that already exist for them.

  (declare (xargs :mode :program :stobjs state))
  (if (endp facts)
      (value nil)
    (er-let* ((r (elab-q-lst (list (car facts)) nil nil ctx wrld state)))
      (if (nth 3 r)
          (er soft ctx
              "The fact ~x0 given to have has a quantifier or set-builder that ~
               has no function yet.  Introduce it with defunz or a theorem ~
               first."
              (car facts))
        (er-let* ((tt (zq-translate-terms (nth 0 r) ctx wrld state))
                  (rest (have-elab-facts (cdr facts) ctx wrld state)))
          (value (cons (car tt) rest)))))))

(defun have-uses (tfs)

; The instances that add each of the facts tfs to a goal that assumes it, as
; f and as (hide f).

  (declare (xargs :mode :program))
  (if (endp tfs)
      nil
    (list* `(:instance have-fact-hide-to-hide (x ,(car tfs)))
           `(:instance have-fact-hide-plain (x ,(car tfs)))
           (have-uses (cdr tfs)))))

(defun have-assume (tfs pspv world)

; The hint that adds the facts tfs to the goal, with hide-forward enabled in
; the goal's theory.

  (declare (xargs :mode :program))
  `(:use ,(have-uses tfs)
    :in-theory
    ',(cons '(:forward-chaining hide-forward)
            (cadr (zqr-goal-theory
                   (acl2::access acl2::rewrite-constant
                                 (acl2::access acl2::prove-spec-var pspv
                                               :rewrite-constant)
                                 :current-enabled-structure)
                   world)))))

(defun have-computed1 (tfs pending split pspv clause world state)

; Tfs are the translated facts still to add.  Split is t once the goal has
; been split on the first of them, on (have-fact (hide f)): the child that
; assumes f has the negation of that literal, the child that proves f has the
; literal itself, and every other goal below the split is below one of those,
; where the hint does nothing.  Pending are the facts split on earlier that
; are not yet in the goal.

  (declare (xargs :mode :program :stobjs state))
  (if (endp tfs)
      (value nil)
    (let* ((tf (car tfs))
           (w (list 'have-fact (list 'hide tf))))
      (cond
       (split
        (cond
         ((member-equal (list 'not w) clause)
          (let ((pending (cons tf pending)))
            (cond ((endp (cdr tfs))
                   (value (have-assume pending pspv world)))
                  ((subsetp-eq (acl2::all-vars (cadr tfs))
                               (acl2::all-vars1-lst clause nil))
                   (value `(:computed-hint-replacement
                            ((have-computed1 ',(cdr tfs) ',pending t pspv
                                             clause world state))
                            :cases ((have-fact (hide ,(cadr tfs)))))))
                  (t
                   ; The next fact waits for its variables; add the facts
                   ; split on so far.
                   (value `(:computed-hint-replacement
                            ((have-computed1 ',(cdr tfs) nil nil pspv clause
                                             world state))
                            ,@(have-assume pending pspv world)))))))
         ((member-equal w clause)
          (value `(:expand ((have-fact (hide ,tf)) (hide ,tf) (have-fact ,tf))
                   ,@(and pending (have-assume pending pspv world)))))
         (t (value nil))))
       ((not (subsetp-eq (acl2::all-vars tf)
                         (acl2::all-vars1-lst clause nil)))
        ; A fact with a variable that is not in the goal waits: the variable
        ; may be one that a later hint introduces, such as the sk0, sk1, ...
        ; of skolemize.
        (value nil))
       (t
        (value `(:computed-hint-replacement
                 ((have-computed1 ',tfs ',pending t pspv clause world state))
                 :cases (,w))))))))

(defun have-computed (facts pspv clause world ctx state)
  (declare (xargs :mode :program :stobjs state))
  (er-let* ((tfs (have-elab-facts facts ctx world state)))
    (have-computed1 tfs nil nil pspv clause world state)))

(defmacro have (&rest facts)

; Needs quant mode.

  `(if (quant-mode-p world)
       (have-computed ',facts pspv clause world ctx state)
     (quant-mode-off-error 'have ctx state)))

;;; When no function matches.  A hint cannot define functions, so:
;;;
;;;   (defquants f1 ... fn), with each fi a quantified formula or set-builder,
;;;   introduces the functions for them (as elaboration does for a theorem),
;;;   and nothing else; the report of quant-rewrite prints such an event.
;;;
;;;   (with-quant-functions event), for a thmz, defthmz or defthmdz event
;;;   whose hints use quant-rewrite: a pre-pass.  The formula is first tried
;;;   with prove$ (with its hints); the formulas reported as having no function
;;;   are introduced with defquants, the props reported as missing are added
;;;   to the :props of the event, and the pre-pass is repeated (at most
;;;   :rounds times); then the event itself is run.  So the proof is done once
;;;   more for each round.

(defmacro defquants-of (owner &rest formulas)

; As defquants, with the functions named after owner (owner$q1, ...), as for
; the quantifiers of a defunz or defthmz named owner.

  `(make-event
    (er-let* ((pr (elab-quantifiers '(list ,@formulas) nil
                                    ',(if owner (cons 'defquants owner)
                                        'defquants)
                                    state)))
      (value (cons 'progn (or (cdr pr) '((value-triple :none))))))))

(defmacro defquants (&rest formulas)
  `(defquants-of nil ,@formulas))

(defun zqr-event-parts (event)

; (formula . keyword-args) of a thmz, defthmz or defthmdz event.

  (declare (xargs :mode :program))
  (if (eq (car event) 'thmz)
      (cons (cadr event) (cddr event))
    (cons (caddr event) (cdddr event))))

(defun zqr-add-props (event props)
  (declare (xargs :mode :program))
  (let* ((pos (if (eq (car event) 'thmz) 2 3))
         (args (nthcdr pos event))
         (old (cadr (assoc-keyword :props args))))
    (append (take pos event)
            (list :props (union-eq old props))
            (thmz-remove-props args))))

(defun zqr-prepass (event rounds state)
  (declare (xargs :mode :program :stobjs state))
  (let* ((parts (zqr-event-parts event))
         (owner (and (not (eq (car event) 'thmz)) (cadr event)))
         (ctx (if owner (cons (car event) owner) 'with-quant-functions)))
    (er-let* ((pr (elab-quantifiers (car parts) nil ctx state)))
      (cond
       ((cdr pr)
        ; The functions of the formula itself first.
        (value `(progn ,@(cdr pr)
                       (with-quant-functions ,event :rounds ,rounds))))
       ((zp rounds) (value event))
       (t
        (er-let* ((tterm (acl2::translate (car pr) t t t ctx (w state)
                                          state)))
          (let* ((user (cadr (assoc-keyword :props (cdr parts))))
                 (props (cons 'zfc (set-difference-eq
                                    (union-eq user
                                              (zq-theorem-props tterm
                                                                (w state)))
                                    '(zfc))))
                 (form (extend-with-props (car pr) props))
                 (hints (cadr (assoc-keyword :hints (cdr parts))))
                 (state (f-put-global 'zqr-missing nil state))
                 (state (f-put-global 'zqr-missing-props nil state)))
            (er-let* ((ok (with-output! :off :all
                            (acl2::prove$ form :hints hints))))
              (let ((missing (f-get-global 'zqr-missing state))
                    (mprops (f-get-global 'zqr-missing-props state)))
                (cond
                 ((or ok (and (null missing) (null mprops)))
                  (value event))
                 (t
                  (value `(progn
                            ,@(and missing
                                   `((defquants-of ,owner ,@missing)))
                            (with-quant-functions
                             ,(if mprops (zqr-add-props event mprops) event)
                             :rounds ,(1- rounds)))))))))))))))

(defmacro with-quant-functions (event &key (rounds '3))
  `(make-event (zqr-prepass ',event ,rounds state)))

;;; Definition-time simplification.  (gen-in name), after name is
;;; defined (as a zsub or zimg, or any function of sets, with defunz),
;;; proves the simplified membership rule
;;;
;;;   name$in:  (equal (in x (name . formals)) m)
;;;
;;; where m is what the hint makes of membership: (in x (name . formals))
;;; rewritten in the current theory (with name$replacement or
;;; name$comprehension, or the definition of name), with its quantifiers and
;;; set-builders planned with the laws.  (A rule for a function that is not a
;;; set-builder is used only where its definition is not opened, for example
;;; when it is disabled.)  The rule is proved with (quant-rewrite), so
;;; nothing more is trusted.  For dom, m is (exists y (in (cons x y) r)): the
;;; theorem in-dom of base.lisp, for free.
;;;
;;;   - If m has a quantifier with no function, it is defined first with
;;;     defquants, and the planning is done again.
;;;   - If m is what the set's own rule gives (the exists of the image, or the
;;;     condition of the zsub), the rule is still made, since it is about
;;;     name and not name$set, with a warning.  If membership does not unfold
;;;     at all, a warning says so and no rule is made.
;;;   - The rule rewrites the same terms as name$replacement or
;;;     name$comprehension, and is tried first, being newer.  Both stay: the
;;;     older one is used when the new one is disabled.  There is no loop
;;;     between them, since m does not mention name.
;;;   - Matching in later elaborations is not affected: it uses zq-table and
;;;     zfc-table, which the rule does not change.  The formula of m is
;;;     elaborated (as any theorem's is) into the functions that the planner
;;;     found, by exact matching.

(defun zqr-membership-plan (name ctx state)

; Returns (mv erp (x m missing how) state): the variable, the simplified
; membership (in x (name . formals)), translated, the formulas with no
; function, and how m compares: :unchanged if it is the membership itself,
; :plain if it is what the set's $comprehension or $replacement rule gives,
; else :simplified.  Name may be any function: membership is rewritten in the
; current theory (which opens a non-recursive definition) and its inner
; quantifiers and set-builders are planned.

  (declare (xargs :mode :program :stobjs state))
  (let* ((wrld (w state))
         (formals (acl2::formals name wrld)))
    (if (not (acl2::function-symbolp name wrld))
        (er soft ctx "~x0 is not a function." name)
      (let* ((body (acl2::body name nil wrld))
             (sname (if (and (consp body)
                             (symbolp (car body))
                             (equal (cdr body) formals)
                             (zqr-set-info (car body) wrld))
                        (car body) ; a defunz around its set, name$set
                      name))
             (sinfo (zqr-set-info sname wrld))
             (call (cons name formals))
             (x (zq-fresh-var 'x formals 0))
             (props (cons 'zfc (set-difference-eq
                                (zq-theorem-props call wrld) '(zfc))))
             (hyps (pairlis$ props (make-list (len props))))
             (names (zqr-binder-names wrld))
             (plain (cond ((null sinfo) nil)
                          ((eq (car sinfo) :zimg)
                           (list* (zimg-exists-name sname) x formals))
                          (t (let ((alist (acons (nth 2 sinfo) x
                                                 (pairlis$ formals formals))))
                               `(if (in ,x ,(acl2::sublis-var alist
                                                              (nth 3 sinfo)))
                                    ,(acl2::sublis-var alist (nth 4 sinfo))
                                  'nil)))))
             (state (f-put-global 'zqr-missing nil state)))
        (er-let* ((m (zqr-simplify-body `(in ,x ,call) hyps *zqr-laws* t
                                        (cons x formals) *zqr-depth* names
                                        ctx wrld state)))
          (value (list x
                       m
                       (f-get-global 'zqr-missing state)
                       (cond ((equal m (zqr-normalize `(in ,x ,call)))
                              :unchanged)
                             ((equal m (zqr-normalize plain)) :plain)
                             (t :simplified)))))))))

(defconst *zqr-rewrite-hint-keywords*
  '(:in-theory :expand :hands-off :restrict :backchain-limit-rw :no-thanks
               :nonlinearp :rw-cache-state))

(defun zqr-goal-rewrite-hints (hints ctx state)

; As defthm? (misc/expander) does for its simplification: the hints at
; "Goal" that apply to rewriting, as a keyword list; hints at "Goal" that only
; make sense in a proof are an error.

  (declare (xargs :mode :program :stobjs state))
  (let* ((pair (and (alistp hints)
                    (assoc-string-equal "Goal" hints)))
         (kws (cdr pair))
         (bad (set-difference-eq (evens kws) *zqr-rewrite-hint-keywords*)))
    (cond ((not (true-listp hints))
           (er soft ctx "The hints must be a list, but ~x0 is not." hints))
          ((not (keyword-value-listp kws))
           (er soft ctx "The hint at \"Goal\" is not a list of hint ~
                         keywords and values: ~x0." kws))
          (bad
           (er soft ctx
               "The hint at \"Goal\" is also used to work out the rule, by ~
                rewriting, where ~&0 make~#0~[s~/~] no sense; only ~&1 do.  ~
                Put ~#0~[it~/them~] on a later goal."
               bad *zqr-rewrite-hint-keywords*))
          (t (value kws)))))

(defun zqr-simplify-set-event (name rule-name hints retry state)
  (declare (xargs :mode :program :stobjs state))
  (let ((ctx 'gen-in))
    (er-let* ((kws (zqr-goal-rewrite-hints hints ctx state))
              (p (state-global-let*
                  ((zqr-rewrite-hints kws))
                  (zqr-membership-plan name ctx state))))
      (let ((x (nth 0 p))
            (m (nth 1 p))
            (missing (nth 2 p))
            (how (nth 3 p))
            (rule-name (or rule-name (packn-pos (list name '$in) name)))
            (wrld (w state)))
        (cond
         ((and missing retry)
          (value `(progn (defquants-of ,rule-name ,@missing)
                         (make-event
                          (zqr-simplify-set-event ',name ',rule-name ',hints
                                                  nil state)))))
         ((eq how :unchanged)
          (pprogn
           (acl2::warning$ ctx "Zq"
                           "Membership in ~x0 does not unfold~@1, so no rule ~
                            ~x2 is made."
                           name
                           (if missing
                               (msg " (no function for ~x0)" missing)
                             "")
                           rule-name)
           (value '(value-triple :skipped))))
         (t
          (pprogn
           (if (eq how :plain)
               (acl2::warning$ ctx "Zq"
                               "The rule ~x0 for ~x1 is the same as the ~
                                definitional rule of its set, stated for ~x1."
                               rule-name name)
             state)
           (value
           `(defthmz ,rule-name
              (equal (in ,x (,name ,@(acl2::formals name wrld)))
                     ,(zqr-untranslate m wrld))
              :hints (,@hints (zq-quant-rewrite-all)))))))))))

(defmacro gen-in (name &key rule-name hints)

; Hints, as for defthm, are for the proof of the rule, with quant-rewrite;
; the rewriting keywords of the hint at "Goal" are also used to work out the
; rule (see zqr-goal-rewrite-hints).

  `(zq-make-event (zqr-simplify-set-event ',name ',rule-name ',hints t
                                          state)))
