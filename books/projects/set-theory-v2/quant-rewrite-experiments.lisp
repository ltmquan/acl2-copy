; License: A 3-clause BSD license.  See the LICENSE file distributed with ACL2.

; Experiment: rewriting inside quantifiers.
;
; A quantifier is an opaque call (zq$k a1 ... an), so ACL2 cannot rewrite its
; body.  The computed hint (quant-rewrite) does it pointwise, by quantifier
; congruence:
;
;   for all x, B(x) <-> B'(x)   implies   (Q x B(x)) <-> (Q x B'(x)).
;
; At a stable goal, for each call C = (zq$k a1 ... an) in the clause (outside
; lambda bodies), with body B (the stored body with the formals replaced by
; a1 ... an and the bound variables renamed to fresh ones):
;
;   1. B is rewritten with rewrite$ (tools/rewrite-dollar), in the current
;      theory, under the hypotheses of the clause (the negations of the
;      literals that do not contain C), preserving iff, giving B'.
;   2. A call C' is found for B': a function in zq-table whose formula B' is
;      an instance of (the matching of quantifiers.lisp, on a normal form of
;      the bodies, see zqr-normalize); or B' itself if it no longer mentions
;      the bound variables; or another call in the clause whose body rewrites
;      to the same formula.  If there is none the formula is reported, with a
;      defquants event to define it, and C is left alone: a hint cannot define
;      functions.  With-quant-functions is a pre-pass that does that.
;   3. The verified clause processor equality-substitute-clause
;      (clause-processors/equality) replaces C by C' in the clause, and adds
;      the goal (implies (not (equal C C')) clause).
;   4. That goal is proved by ACL2, with a hint: the definitions of C and C'
;      (C = B(w), C' = B''(w') for their Skolem witnesses w, w') and the
;      -suff (exists) or -necc (forall) theorem of each instantiated at the
;      other's witness.  Then the verified clause processor
;      generalize-termlist-cp (clause-processors/generalize) replaces C, C', w
;      and w' by fresh variables, so that what is left is quantifier-free and
;      about the bodies only: B(w) <-> B'(w) and B(w') <-> B'(w'), which the
;      rewriter proves as it did in step 1.
;
; Steps 1 and 2 only propose C'; the equality is proved.  So nothing is
; trusted beyond ACL2 and two verified clause processors (no trust tag).
;
; (quant-rewrite-laws) also applies, in step 1, after rewriting:
;
;   one-point:      (exists X (and ... (equal x t) ...))
;                     <-> (exists X-{x} B[x := t]),
;                   and the same for forall with the hypothesis of an implies,
;                   for x among the bound variables X and t not mentioning X;
;   pair splitting: (exists X (and ... (consp p) ...))
;                     <-> (exists X-{p}+{a,b} B[p := (cons a b)]),
;                   and the same for forall,
;
; and rewrites again (a few times).  A step maps the bound variables X to Y
; with substitutions sigma (X to terms over Y) and tau (Y to terms over X):
; for exists, B(sigma) <-> B' and B -> B'(tau).  Steps compose, and the
; justification of step 4 uses the -suff/-necc instances at sigma(w') and
; tau(w) instead of w' and w.
;
; These are experiments: the code is here rather than in quantifiers.lisp, and
; the tests are at the end.

(in-package "ZF")

(include-book "base")
(include-book "clause-processors/equality" :dir :system)
(include-book "clause-processors/generalize" :dir :system)
(include-book "tools/rewrite-dollar" :dir :system)
(include-book "tools/prove-dollar" :dir :system)
(include-book "std/testing/must-fail" :dir :system)

; Clause-processors/generalize includes std/util/define, which sets
; untranslate-preprocess (see the warning in quantifiers.lisp), so calls of
; zq$n would print as calls.  Install the display of quantifiers.lisp again.
(table acl2::user-defined-functions-table
       'acl2::untranslate-preprocess
       'zq-untranslate-preprocess)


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

;;; Calls of quantified functions in a clause (outside lambda bodies).

(defun zqr-calls (clause wrld)
  (declare (xargs :mode :program))
  (reverse (strip-cars (zq-quant-calls-lst clause
                                           (table-alist 'zq-table wrld)
                                           nil))))

(defun zqr-hyps (call clause)

; The hypotheses of clause for rewriting inside call: the negations of the
; literals that do not contain call.

  (declare (xargs :mode :program))
  (cond ((endp clause) nil)
        ((acl2::occur call (car clause)) (zqr-hyps call (cdr clause)))
        (t (cons (acl2::dumb-negate-lit (car clause))
                 (zqr-hyps call (cdr clause))))))

;;; Finding the call for a body.  The rewriter does not give bodies in the
;;; form that translate gives them (for example, implies and and become
;;; nested ifs), so bodies are compared in a normal form: (implies a b),
;;; (not a) and (or a b) become ifs, (if a 't 'nil) becomes a, and
;;; conjunctions are associated to the right.  This is a heuristic for finding
;;; a candidate only, as the equality is proved later.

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
       (cond ((and (equal b acl2::*t*) (equal c acl2::*nil*)) a)
             ((equal c acl2::*nil*)
              (zqr-conjoin (append (zqr-conjuncts a) (zqr-conjuncts b))))
             (t (list 'if a b c)))))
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

(defun zqr-find (kind bound tbody wrld)

; Nil, or a call of a function in zq-table whose formula, normalized, the
; normalized formula (kind bound tbody) is an instance of, with bound matched
; in order.

  (declare (xargs :mode :program))
  (let* ((tbody (zqr-normalize tbody))
         (balist (zq-canonical-vars 'zq-b 0 bound))
         (best (zq-match-cands
                (zqr-norm-cands
                 (zq-table-cands (table-alist 'zq-table wrld) nil wrld))
                (list kind (len bound))
                (list (acl2::sublis-var balist tbody))
                (strip-cdrs balist) nil)))
    (and best (cons (nth 0 best) (nth 1 best)))))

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

(defun zqr-point-1 (x bound conjuncts)

; A term t with (equal x t) or (equal t x) among conjuncts, with no bound
; variable in t.

  (declare (xargs :mode :program))
  (if (endp conjuncts)
      nil
    (let ((c (car conjuncts)))
      (case-match c
        (('equal a b)
         (cond ((and (eq a x)
                     (not (intersectp-eq bound (acl2::all-vars b))))
                b)
               ((and (eq b x)
                     (not (intersectp-eq bound (acl2::all-vars a))))
                a)
               (t (zqr-point-1 x bound (cdr conjuncts)))))
        (& (zqr-point-1 x bound (cdr conjuncts)))))))

(defun zqr-one-point (xs bound conjuncts)

; (x . t) for the first x in xs that has a point t, or nil.

  (declare (xargs :mode :program))
  (if (endp xs)
      nil
    (let ((tt (zqr-point-1 (car xs) bound conjuncts)))
      (if tt
          (cons (car xs) tt)
        (zqr-one-point (cdr xs) bound conjuncts)))))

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

(defun zqr-law-step (kind bound tbody avoid)

; One law applied to (kind bound tbody), or nil: (law bound2 body2 sigma tau),
; where sigma maps bound to terms over bound2 and tau maps bound2 to terms
; over bound.

  (declare (xargs :mode :program))
  (let* ((conjuncts (zqr-guard-conjuncts kind tbody))
         (pt (zqr-one-point bound bound conjuncts)))
    (if pt
        (let* ((x (car pt))
               (bound2 (remove1-eq x bound)))
          (list :one-point bound2
                (acl2::sublis-var (list pt) tbody)
                (cons pt (zqr-identity bound2))
                (zqr-identity bound2)))
      (let ((p (zqr-pair-var bound conjuncts)))
        (and p
             (let* ((a (zq-fresh-var (packn-pos (list p '-a) p) avoid 0))
                    (b (zq-fresh-var (packn-pos (list p '-b) p)
                                     (cons a avoid) 0))
                    (bound2 (append (remove1-eq p bound) (list a b))))
               (list :pair-split bound2
                     (acl2::sublis-var (list (cons p `(cons ,a ,b))) tbody)
                     (acons p `(cons ,a ,b)
                            (zqr-identity (remove1-eq p bound)))
                     (list* (cons a `(car ,p)) (cons b `(cdr ,p))
                            (zqr-identity (remove1-eq p bound))))))))))

;;; Rewriting one call.

(defun zqr-rewrite-body (tbody hyps ctx state)
  (declare (xargs :mode :program :stobjs state))
  (mv-let (erp val state)
    (acl2::rewrite$ tbody
                    :hyps hyps
                    :equiv 'iff
                    :prove-forced-assumptions nil
                    :ctx ctx)
    (value (zqr-normalize (if erp tbody (car val))))))

(defun zqr-simplify (n kind bound tbody sigma tau laws hyps avoid ctx state)

; Rewrite tbody, then apply laws (if laws is non-nil) and rewrite again, at
; most n times.  Returns (mv erp (bound tbody sigma tau laws-used) state).

  (declare (xargs :mode :program :stobjs state))
  (er-let* ((new (zqr-rewrite-body tbody hyps ctx state)))
    (let ((step (and laws
                     (not (zp n))
                     bound
                     (zqr-law-step kind bound new
                                   (union-eq bound avoid)))))
      (if (null step)
          (value (list bound new sigma tau nil))
        (er-let* ((r (zqr-simplify
                      (1- n) kind (nth 1 step) (nth 2 step)
                      (zqr-subst-compose sigma (nth 3 step))
                      (zqr-subst-compose (nth 4 step) tau)
                      laws hyps (union-eq (nth 1 step) avoid) ctx state)))
          (value (list (nth 0 r) (nth 1 r) (nth 2 r) (nth 3 r)
                       (cons (car step) (nth 4 r)))))))))

(defun zqr-rewrite-call (call clause laws ctx wrld state)

; Returns (mv erp r state), where r is nil if nothing changes, (:none
; formula fresh sigma tau) if no function matches the result, and otherwise
; (new sigma tau laws-used) with new the replacement for call.

  (declare (xargs :mode :program :stobjs state))
  (let* ((info (zqr-info (car call) wrld))
         (formals (nth 0 info))
         (kind (nth 1 info))
         (bound (nth 2 info))
         (tbody (nth 3 info))
         (avoid (acl2::all-vars1-lst clause nil))
         (ren (zq-fresh-vars bound avoid))
         (fresh (strip-cdrs ren))
         (body (acl2::sublis-var (append ren (pairlis$ formals (cdr call)))
                                 tbody)))
    (er-let* ((s (zqr-simplify 4 kind fresh body
                               (zqr-identity fresh) (zqr-identity fresh)
                               laws (zqr-hyps call clause)
                               (union-eq fresh avoid) ctx state)))
      (let* ((bound2 (nth 0 s))
             (new (nth 1 s))
             (sigma (nth 2 s))
             (tau (nth 3 s))
             (used (nth 4 s)))
        (cond
         ((not (intersectp-eq bound2 (acl2::all-vars new)))
          (value (list new (cons bound2 sigma) nil (cons :const used))))
         (t
          (let ((found (zqr-find kind bound2 new wrld)))
            (cond ((null found)
                   (value (list :none (list kind bound2 new) fresh sigma
                                tau)))
                  ((equal found call) (value nil))
                  (t (value (list found
                                  ; sigma and tau in the order of bound2
                                  (cons bound2 sigma)
                                  tau used)))))))))))

(defun zqr-rewrite-calls (calls clause laws seen ctx wrld state)

; Returns (mv erp (pairs . nones) state): pairs (call new sigma tau used) to
; substitute, and (call formula fresh sigma tau) for calls with no function.

  (declare (xargs :mode :program :stobjs state))
  (cond
   ((endp calls) (value (cons nil nil)))
   ((member-equal (car calls) seen)
    (zqr-rewrite-calls (cdr calls) clause laws seen ctx wrld state))
   (t
    (er-let* ((r (zqr-rewrite-call (car calls) clause laws ctx wrld state))
              (rest (zqr-rewrite-calls (cdr calls) clause laws seen ctx wrld
                                       state)))
      (cond ((null r) (value rest))
            ((eq (car r) :none)
             (value (cons (car rest)
                          (cons (cons (car calls) (cdr r)) (cdr rest)))))
            (t (value (cons (cons (cons (car calls) r) (car rest))
                            (cdr rest)))))))))

;;; Two calls in the clause whose rewritten formulas are the same, with no
;;; function for that formula: the first becomes the second.

(defun zqr-same-formula (f1 f2)
  (declare (xargs :mode :program))
  (and (eq (nth 0 f1) (nth 0 f2))
       (eql (len (nth 1 f1)) (len (nth 1 f2)))
       (equal (nth 2 f1)
              (zqr-normalize
               (acl2::sublis-var (pairlis$ (nth 1 f2) (nth 1 f1))
                                 (nth 2 f2))))))

(defun zqr-cross-pair (n1 n2)

; The pair (call1 call2 sigma tau used) for replacing call1 by call2, where
; n1 and n2 are (call formula fresh sigma tau).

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
    (list (nth 0 n1) (nth 0 n2) (cons x2 sigma) tau '(:cross))))

(defun zqr-cross-1 (n1 nones sources)
  (declare (xargs :mode :program))
  (cond ((endp nones) nil)
        ((and (not (equal (nth 0 n1) (nth 0 (car nones))))
              (not (member-equal (nth 0 (car nones)) sources))
              (zqr-same-formula (nth 1 n1) (nth 1 (car nones))))
         (zqr-cross-pair n1 (car nones)))
        (t (zqr-cross-1 n1 (cdr nones) sources))))

(defun zqr-cross (nones all sources targets)

; Returns (pairs . formulas).  Sources are the calls already replaced, and
; targets the calls they are replaced by, which stay.

  (declare (xargs :mode :program))
  (if (endp nones)
      (cons nil nil)
    (let* ((n1 (car nones))
           (pair (and (not (member-equal (nth 0 n1) targets))
                      (zqr-cross-1 n1 all sources)))
           (rest (zqr-cross (cdr nones) all
                            (if pair (cons (nth 0 n1) sources) sources)
                            (if pair (cons (nth 1 pair) targets) targets))))
      (cond (pair (cons (cons pair (car rest)) (cdr rest)))
            ((member-equal (nth 0 n1) targets) rest)
            (t (cons (car rest) (cons (nth 1 n1) (cdr rest))))))))

;;; Justification of (equal call new): expand both, and instantiate the
;;; -suff/-necc theorem of each at the other's witness, through sigma and
;;; tau.

(defun zqr-instance (info call terms)
  (declare (xargs :mode :program))
  `(:instance ,(nth 4 info)
              ,@(pairlis$ (nth 0 info) (pairlis$ (cdr call) nil))
              ,@(pairlis$ (nth 2 info) (pairlis$ terms nil))))

(defun zqr-def (info call)
  (declare (xargs :mode :program))
  `(:instance ,(car call)
              ,@(pairlis$ (nth 0 info) (pairlis$ (cdr call) nil))))

(defun zqr-justification-hint (pair wrld)

; Uses the definitions of call and new and the instances, then (in the next
; goal) generalizes call, new and their Skolem witness terms to fresh
; variables.  The goal is then about the bodies only: no rule about the
; quantified functions (such as coi's -by-multiplicity rules) applies, and the
; witness terms, which contain the arguments, do not make ACL2's substitution
; of equalities loop.

  (declare (xargs :mode :program))
  (let* ((call (nth 0 pair))
         (new (nth 1 pair))
         (sigma (nth 2 pair))
         (tau (nth 3 pair))
         (used (nth 4 pair))
         (info (zqr-info (car call) wrld))
         (w (zqr-witnesses info call))
         (wcall (cons (nth 5 info) (cdr call))))
    (if (eq (car used) :const)
        ; New has no bound variables: the body at the witness is new, and
        ; the -suff/-necc theorem at any point (sigma) gives the converse.
        (let ((terms (acl2::sublis-var-lst
                      (pairlis$ (car sigma)
                                (make-list (len (car sigma))
                                           :initial-element acl2::*nil*))
                      (strip-cdrs (cdr sigma)))))
          `(:computed-hint-replacement
            ((zqr-generalize '(,call ,wcall) clause))
            :use (,(zqr-def info call)
                  ,(zqr-instance info call terms))))
      (let* ((bound2 (car sigma))
             (sigma (cdr sigma))
             (info2 (zqr-info (car new) wrld))
             (w2 (zqr-witnesses info2 new))
             (wcall2 (cons (nth 5 info2) (cdr new)))
             ; old at sigma(w2), new at tau(w)
             (sig-w2 (acl2::sublis-var-lst (pairlis$ bound2 w2)
                                           (strip-cdrs sigma)))
             (tau-w (acl2::sublis-var-lst
                     (pairlis$ (strip-cars sigma) w)
                     (sublis-var-to-terms bound2 tau))))
        `(:computed-hint-replacement
          ((zqr-generalize '(,call ,new ,wcall ,wcall2) clause))
          :use (,(zqr-def info call)
                ,(zqr-def info2 new)
                ,(zqr-instance info call sig-w2)
                ,(zqr-instance info2 new tau-w)))))))

(defun zqr-generalize (wterms clause)
  (declare (xargs :mode :program))
  (declare (ignore clause))
  `(:clause-processor
    (acl2::generalize-termlist-cp clause '(,wterms zqw))))

;;; The computed hint.

(defun zqr-untranslate-formula (f)
  (declare (xargs :mode :program))
  (list (nth 0 f)
        (if (cdr (nth 1 f)) (nth 1 f) (car (nth 1 f)))
        (acl2::untranslate (nth 2 f) t nil)))

(defun zqr-untranslate-formulas (fs)
  (declare (xargs :mode :program))
  (if (endp fs)
      nil
    (cons (zqr-untranslate-formula (car fs))
          (zqr-untranslate-formulas (cdr fs)))))

(defun zqr-report (formulas state)

; Prints the formulas that have no function, as a defquants event that
; introduces functions for them, and records them in the state global
; zqr-missing (for with-quant-functions).

  (declare (xargs :mode :program :stobjs state))
  (if (endp formulas)
      state
    (let ((old (and (f-boundp-global 'zqr-missing state)
                    (f-get-global 'zqr-missing state))))
      (prog2$
       (cw "~|Quant-rewrite: no function matches the rewritten ~
            quantifier~#0~[~/s~].  To allow the rewrite, define ~
            ~#0~[it~/them~] first with~%  ~x1~%or use with-quant-functions.~%"
           (if (cdr formulas) 1 0)
           (cons 'defquants formulas))
       (f-put-global 'zqr-missing (union-equal formulas old) state)))))

(defun zqr-pairs-to-alist (pairs)
  (declare (xargs :mode :program))
  (if (endp pairs)
      nil
    (acons (nth 0 (car pairs)) (nth 1 (car pairs))
           (zqr-pairs-to-alist (cdr pairs)))))

(defun zqr-find-pending (lit pending)
  (declare (xargs :mode :program))
  (cond ((endp pending) nil)
        ((equal lit `(equal ,(nth 0 (car pending)) ,(nth 1 (car pending))))
         (car pending))
        (t (zqr-find-pending lit (cdr pending)))))

(defun zqr-computed (pending laws seen clause stable world ctx state)

; Pending is the list of (call new sigma tau used) just substituted, whose
; justification goals are recognized by their first literal.

  (declare (xargs :mode :program :stobjs state))
  (let ((just (zqr-find-pending (car clause) pending)))
    (cond
     (just (value (zqr-justification-hint just world)))
     ((not stable) (value nil))
     (t
      (er-let* ((r (zqr-rewrite-calls (zqr-calls clause world) clause laws
                                      seen ctx world state)))
        (let* ((c (zqr-cross (cdr r) (cdr r) nil nil))
               (pairs (append (car r) (car c)))
               (state (zqr-report (zqr-untranslate-formulas (cdr c))
                                  state)))
           (value
            (and pairs
                 `(:computed-hint-replacement
                   ((zqr-computed ',pairs ',laws
                                  ',(append (strip-cars pairs) seen)
                                  clause stable-under-simplificationp world
                                  ctx state))
                   :clause-processor
                   (acl2::equality-substitute-clause
                    clause ',(zqr-pairs-to-alist pairs) state))))))))))

(defmacro quant-rewrite ()
  `(zqr-computed nil nil nil clause stable-under-simplificationp world ctx
                 state))

(defmacro quant-rewrite-laws ()
  `(zqr-computed nil t nil clause stable-under-simplificationp world ctx
                 state))

;;; When no function matches.  A hint cannot define functions, so:
;;;
;;;   (defquants f1 ... fn), with each fi a quantified formula, introduces the
;;;   functions for them (as elaboration does for a theorem), and nothing
;;;   else; the report of quant-rewrite prints such an event.
;;;
;;;   (with-quant-functions event), for a thmz, defthmz or defthmdz event
;;;   whose hints use quant-rewrite: a pre-pass.  The formula is first tried
;;;   with prove$ (with its hints); the formulas reported as having no function
;;;   are introduced with defquants, and the pre-pass is repeated (at most
;;;   :rounds times), and then the event itself is run.  The proof is done once
;;;   more for each round.

(defmacro defquants (&rest formulas)
  `(make-event
    (er-let* ((pr (elab-quantifiers '(list ,@formulas) nil 'defquants state)))
      (value (cons 'progn (or (cdr pr) '((value-triple :none))))))))

(defun zqr-event-parts (event)

; (formula . keyword-args) of a thmz, defthmz or defthmdz event.

  (declare (xargs :mode :program))
  (if (eq (car event) 'thmz)
      (cons (cadr event) (cddr event))
    (cons (caddr event) (cdddr event))))

(defun zqr-prepass (event rounds state)
  (declare (xargs :mode :program :stobjs state))
  (let* ((parts (zqr-event-parts event))
         (ctx 'with-quant-functions))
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
          (let* ((props (cons 'zfc (set-difference-eq
                                    (zq-theorem-props tterm (w state))
                                    '(zfc))))
                 (form (extend-with-props (car pr) props))
                 (hints (cadr (assoc-keyword :hints (cdr parts))))
                 (state (f-put-global 'zqr-missing nil state)))
            (er-let* ((ok (with-output! :off :all
                            (acl2::prove$ form :hints hints))))
              (let ((missing (f-get-global 'zqr-missing state)))
                (if (and (not ok) missing)
                    (value `(progn (defquants ,@missing)
                                   (with-quant-functions
                                    ,event :rounds ,(1- rounds))))
                  (value event)))))))))))

(defmacro with-quant-functions (event &key (rounds '3))
  `(make-event (zqr-prepass ',event ,rounds state)))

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
      :hints ((quant-rewrite)))

; The same for forall.  The rewriter returns the body as nested ifs, which
; matches the implies of the right side after normalization.
(thmz (equal (forall p (implies (in p (zsub q r (consp q)))
                                (in (car p) a)))
             (forall p (implies (and (in p r) (consp p))
                                (in (car p) a))))
      :hints ((quant-rewrite)))

; Two bound variables.
(thmz (equal (exists (p u) (and (in p (zsub q r (consp q))) (in u p)))
             (exists (p u) (and (in p r) (consp p) (in u p))))
      :hints ((quant-rewrite)))

; The body no longer mentions the bound variable after rewriting.
(thmz (equal (exists y (and (in a b) (equal (car (cons a y)) a)))
             (in a b))
      :hints ((quant-rewrite)))

; Two calls whose bodies rewrite to the same formula, which has no function:
; one call becomes the other.
(thmz (equal (exists p (and (in p (zsub q r (consp q))) (in (car p) a)))
             (exists p (and (in p (zsub q r (consp q)))
                            (in p (zsub q r (consp q)))
                            (in (car p) a))))
      :hints ((quant-rewrite)))

;;; In-dom

; Pointwise only: the exists of dom is rewritten to
;   (exists p (and (in p r) (consp p) (equal x (car p)))),
; which has no function yet, so the hint reports it (with a defquants event to
; define it) and the proof fails.
(acl2::must-fail
 (defthmz in-dom-pointwise
   (equal (in x (dom r))
          (exists y (in (cons x y) r)))
   :hints ((quant-rewrite))))

; Once the function exists, the pointwise rewrite gives the checkpoint
;   (equal (exists p1 (and (in p1 r) (consp p1) (equal x (car p1))))
;          (exists y1 (in (cons x y1) r))),
; (see the output of the second failure below), which coi's hints do not
; prove, as the quantifiers are under equal.
(defquants (exists p (and (in p r) (consp p) (equal x (car p)))))

(acl2::must-fail
 (defthmz in-dom-pointwise
   (equal (in x (dom r))
          (exists y (in (cons x y) r)))
   :hints ((quant-rewrite))))

; With-quant-functions runs the pre-pass: the formula reported by the first
; attempt gets a function (zq$n), and then the event is run.  Here the
; rewritten goal, an equality of booleans, is split into two implications,
; which coi's hints prove.  (The formula is ran's analogue of the one above,
; which has no function yet.)

(defthmd equal-booleans-as-implies
  (implies (and (booleanp a) (booleanp b))
           (equal (equal a b)
                  (and (implies a b) (implies b a)))))

(with-quant-functions
 (defthmz in-ran-pointwise
   (equal (in y (ran r))
          (exists x (in (cons x y) r)))
   :hints ((quant-rewrite)
           ("Subgoal 2" :in-theory (enable equal-booleans-as-implies))
           (quant::skosimp)
           (quant::inst?))))

; With the laws: pair splitting (p := (cons a b), from (consp p)) and then the
; one-point rule (a := x, from (equal x a)) turn the exists of dom into
; (exists y (in (cons x y) r)), and the theorem is proved outright.
(defthmz in-dom
  (equal (in x (dom r))
         (exists y (in (cons x y) r)))
  :hints ((quant-rewrite-laws)))

; The same for ran, with the one-point rule on the second component.
(defthmz in-ran
  (equal (in y (ran r))
         (exists x (in (cons x y) r)))
  :hints ((quant-rewrite-laws)))

;;; The one-point rule for forall.
(thmz (equal (forall y (implies (and (in y b) (equal y (car x)))
                                (in y c)))
             (implies (in (car x) b) (in (car x) c)))
      :hints ((quant-rewrite-laws)))
