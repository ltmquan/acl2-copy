; Copyright (C) 2025, Matt Kaufmann
; Written by Matt Kaufmann
; License: A 3-clause BSD license.  See the LICENSE file distributed with ACL2.

(in-package "ZF")

; Experiment: definitions here use defunz, and quantified statements use
; forall and exists directly (see quantifiers.lisp), so there are no auxiliary
; defun-sks such as Matt's in-in.
(include-book "quantifiers")

;;; This is the core of Matt Kaufmann's projects/set-theory/base.lisp, kept as
;;; the starting point for a redesign (see NOTES.md): the Preliminaries
;;; (including thmz, defthmz and defthmdz), the Primitives (the axioms, and the
;;; ztriple encoding of ACL2 atoms), and the zfc table without the scheme
;;; macros zsub and zfn, which are to be redesigned.

;;; TABLE OF CONTENTS:
;;; Preliminaries
;;; Primitives
;;; Zfc-table

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
;;; Preliminaries
;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defun char-listp0 (x)
  (declare (xargs :guard t))
  (if (consp x)
      (and (characterp (car x))
           (char-listp0 (cdr x)))
    (equal x 0)))

(defun make-listp0 (x)
  (declare (xargs :guard t))
  (if (consp x)
      (cons (car x)
            (make-listp0 (cdr x)))
    0))

(defun prefix-symbol (prefix sym)
  (declare (type string prefix)
           (type symbol sym))
  (fix-intern-in-pkg-of-sym
   (concatenate 'string prefix (symbol-name sym))
   sym))

(defun suffix-symbol (suffix sym)
  (declare (type string suffix)
           (type symbol sym))
  (fix-intern-in-pkg-of-sym
   (concatenate 'string (symbol-name sym) suffix)
   sym))

(defun props-to-hyps (lst)
  (declare (xargs :guard (true-listp lst)))
  (pairlis-x2 lst nil))

(defun force-props (lst)
  (declare (xargs :guard (true-listp lst)))
  (pairlis-x1 'force
              (pairlis-x2 (props-to-hyps lst) nil)))

(defun extend-with-props (form props)
  (declare (xargs :guard (symbol-listp props)))
  (mv-let (hyps concl)
    (case-match form
      (('implies ('and . x) y)
       (mv (and (true-listp x) ; always true; needed for guard proof
                x)
           y))
      (('implies x y)
       (mv (list x) y))
      (& (mv nil form)))
    (list 'implies
          (conjoin-untranslated-terms (append hyps (force-props props)))
          concl)))

(defun unbound-keys (syms alist)
  (declare (xargs :guard (true-listp syms)))
  (cond ((endp syms) nil)
        ((hons-assoc-equal (car syms) alist) ; avoid assoc guard issue
         (unbound-keys (cdr syms) alist))
        (t (cons (car syms)
                 (unbound-keys (cdr syms) alist)))))

(defun check-props-fn (lst ctx state)

; This function references zfc-table, whose introduction is delayed until later
; below when the necessary infrastructure is available for that.

  (declare (xargs :stobjs state :guard (error1-state-p state)))
  (cond ((not (symbol-listp lst))
         (er soft ctx
             "The :props argument must be a list of symbols, but ~x0 is not."
             lst))
        ((unbound-keys lst (table-alist 'zfc-table (w state)))
         (er soft ctx
             "Every symbol in the :props argument must be a key of the table, ~
              ~x0, to indicate that it is justified by the assumption that we ~
              are working in ACL2/ZFC.  However, ~&1 ~#1~[is~/are~] not such ~
              ~#1~[a key~/keys~]."
             'zfc-table
             (unbound-keys lst (table-alist 'zfc-table (w state)))))
        (t (value nil))))

(defmacro check-props (ctx lst)
  `(make-event
    (er-progn (check-props-fn ',lst ',ctx state)
              (value '(value-triple nil)))
    :on-behalf-of :quiet
    :check-expansion t
    :expansion? (value-triple nil)))

(defun thmz-fn (event)

; Despite the name, this function may be applied to any defthmz, defthmdz, or
; thmz event, to extend its formula's hypotheses with calls of the zero-ary
; functions in its :props argument, default (zfc).

  (declare (xargs :guard (and (true-listp event)
                              (member-eq (car event)
                                         '(thmz defthmz defthmdz)))))
  (mv-let (macro-name name form1 args)
    (cond ((eq (car event) 'thmz)
           (mv 'thm nil (cadr event) (cddr event)))
          (t
           (mv (if (eq (car event) 'defthmz)
                   'defthm
                 'defthmd)
               (cadr event) (caddr event) (cdddr event))))
    (let ((p (position :props args :test 'eq)))
      (mv-let (props props-p args)
        (cond ((null p) (mv '(zfc) nil args))
              (t (mv (nth (1+ p) args)
                     t
                     (append (take p args)
                             (nthcdr (+ 2 p) args)))))
        (let ((ev `(,macro-name ,@(and name (list name))
                                ,(extend-with-props form1

; The check-props call below will guarantee that (symbol-listp props) holds
; before submitting ev.

                                                    (and (symbol-listp props)
                                                         props))
                                ,@args)))
          (cond (props-p `(progn (check-props ,(car event) ,props)
                                 ,ev))
                (t ev)))))))

(defun thmz-remove-props (args)
  (declare (xargs :mode :program))
  (cond ((or (endp args) (endp (cdr args))) args)
        ((eq (car args) :props) (cddr args))
        (t (list* (car args) (cadr args) (thmz-remove-props (cddr args))))))

(defun thmz-props-event (event pos state)

  (declare (xargs :mode :program :stobjs state))
  (let* ((wrld (w state))
         (args (nthcdr (1+ pos) event))
         (tail (assoc-keyword :props args))
         (user (cadr tail)))
    (if (or (not (assoc-eq 'zfc (table-alist 'zfc-table wrld)))
            (not (symbol-listp user)))
        (value (thmz-fn event))
      (er-let* ((tterm (acl2::translate (nth pos event) t t t (car event) wrld
                                        state)))
        (let* ((computed (zq-theorem-props tterm wrld))
               (props (cons 'zfc
                            (set-difference-eq
                             (append user (set-difference-eq computed user))
                             '(zfc)))))
          (if (and (null tail) (equal props '(zfc)))
              (value (thmz-fn event))
            (value (thmz-fn (append (take (1+ pos) event)
                                    (list :props props)
                                    (thmz-remove-props args))))))))))

(defun thmz-elaborate-event (event pos state)
  (declare (xargs :mode :program :stobjs state))
  (if (zq-has-quantifier (nth pos event))
      (er-let* ((pr (elab-quantifiers (nth pos event) nil (car event) state)))
        (let ((event2 (update-nth pos (car pr) event)))
          (if (cdr pr)
              (value `(progn ,@(cdr pr)
                             (make-event
                              (thmz-props-event ',event2 ,pos state))))
            (thmz-props-event event2 pos state))))
    (thmz-props-event event pos state)))

(defun thmz-quantifiers-fn (event)
  (declare (xargs :mode :program))
  (let ((pos (if (eq (car event) 'thmz) 1 2)))
    `(make-event (thmz-elaborate-event ',event ,pos state))))

(defmacro thmz (&whole ev &rest args)
  (declare (ignore args))
  (thmz-quantifiers-fn ev))

(defmacro defthmz (&whole ev &rest args)
  (declare (ignore args))
  (thmz-quantifiers-fn ev))

(defmacro defthmdz (&whole ev &rest args)
  (declare (ignore args))
  (thmz-quantifiers-fn ev))

(defun zq-dcl-items (dcls)
  (declare (xargs :mode :program))
  (if (endp dcls)
      nil
    (append (and (consp (car dcls))
                 (eq (car (car dcls)) 'declare)
                 (cdr (car dcls)))
            (zq-dcl-items (cdr dcls)))))

(defun zq-xargs-values (items key)
  (declare (xargs :mode :program))
  (cond ((endp items) nil)
        ((and (consp (car items))
              (eq (car (car items)) 'xargs))
         (let ((tail (assoc-keyword key (cdr (car items)))))
           (append (and tail (list (cadr tail)))
                   (zq-xargs-values (cdr items) key))))
        (t (zq-xargs-values (cdr items) key))))

(defun zq-has-type-dcl (items)
  (declare (xargs :mode :program))
  (cond ((endp items) nil)
        ((and (consp (car items))
              (eq (car (car items)) 'type))
         t)
        (t (zq-has-type-dcl (cdr items)))))

(defun zq-verify-p (items wrld)
  (declare (xargs :mode :program))
  (let ((vg (zq-xargs-values items :verify-guards)))
    (if vg
        (car (last vg))
      (let ((eagerness (acl2::default-verify-guards-eagerness wrld)))
        (cond ((eql eagerness 0) nil)
              ((eql eagerness 1)
               (or (zq-xargs-values items :guard)
                   (zq-xargs-values items :stobjs)
                   (zq-has-type-dcl items)))
              (t t))))))

(defun zq-remove-keywords (keys kv)
  (declare (xargs :mode :program))
  (cond ((or (endp kv) (endp (cdr kv))) kv)
        ((member-eq (car kv) keys) (zq-remove-keywords keys (cddr kv)))
        (t (list* (car kv) (cadr kv) (zq-remove-keywords keys (cddr kv))))))

(defun zq-strip-items (items)
  (declare (xargs :mode :program))
  (cond ((endp items) nil)
        ((and (consp (car items))
              (eq (car (car items)) 'xargs))
         (let ((kv (zq-remove-keywords '(:verify-guards :guard-hints
                                                        :guard-debug
                                                        :guard-simplify)
                                       (cdr (car items)))))
           (if kv
               (cons (cons 'xargs kv) (zq-strip-items (cdr items)))
             (zq-strip-items (cdr items)))))
        (t (cons (car items) (zq-strip-items (cdr items))))))

(defun zq-verify-guards-event (name items)
  (declare (xargs :mode :program))
  (let ((hints (zq-xargs-values items :guard-hints))
        (debug (zq-xargs-values items :guard-debug))
        (simp (zq-xargs-values items :guard-simplify)))
    `(verify-guards ,name
                    ,@(and hints `(:hints ,(car (last hints))))
                    ,@(and debug `(:guard-debug ,(car (last debug))))
                    ,@(and simp `(:guard-simplify ,(car (last simp)))))))

(defun zq-split-defunz (rest)

  (declare (xargs :mode :program))
  (cond ((endp rest) (mv nil nil nil))
        ((or (stringp (car rest))
             (and (consp (car rest))
                  (eq (car (car rest)) 'declare)))
         (mv-let (dcls body opts)
           (zq-split-defunz (cdr rest))
           (mv (cons (car rest) dcls) body opts)))
        (t (mv nil (car rest) (cdr rest)))))

(defun zq-type-guards (spec vars wrld)
  (declare (xargs :mode :program))
  (if (endp vars)
      nil
    (cons (acl2::translate-declaration-to-guard spec (car vars) wrld)
          (zq-type-guards spec (cdr vars) wrld))))

(defun zq-set-guard-terms (items wrld)
  (declare (xargs :mode :program))
  (cond ((endp items) nil)
        ((and (consp (car items))
              (eq (car (car items)) 'xargs)
              (keyword-value-listp (cdr (car items)))
              (subsetp-eq (evens (cdr (car items)))
                          '(:guard :verify-guards)))
         (let ((tail (assoc-keyword :guard (cdr (car items))))
               (rest (zq-set-guard-terms (cdr items) wrld)))
           (and (not (eq rest :bad))
                (if tail (cons (cadr tail) rest) rest))))
        ((and (consp (car items))
              (eq (car (car items)) 'type)
              (consp (cdr (car items))))
         (let ((rest (zq-set-guard-terms (cdr items) wrld)))
           (and (not (eq rest :bad))
                (append (zq-type-guards (cadr (car items)) (cddr (car items))
                                        wrld)
                        rest))))
        (t :bad)))

(defun defunz-set-events (name args dcls body kind disable ctx wrld state)

; Name is defined by defun as a call of name$set, the function for the set:
; (defun name args (name$set . args)).  Name$set is introduced by zsub-define
; or zimg-events, as Matt's zsub does, with its rules ($comprehension or
; $replacement) under the hypothesis name$set$prop.  So name has a definition
; rule, as for any defunz, and (disable name) makes it opaque.  Zs-alias-table
; maps name$set to name, so that later sets with the same formula become calls
; of name.

  (declare (xargs :mode :program :stobjs state))
  (let ((terms (zq-set-guard-terms (zq-dcl-items dcls) wrld))
        (inner (packn-pos (list name '$set) name)))
    (if (eq terms :bad)
        (er soft ctx
            "Only guards (xargs :guard and type declarations) are supported ~
             when the body is a ~x0 at the top, as for ~x1."
            (car body) name)
      (er-let* ((p (elab-zsub-parts body nil nil ctx wrld state)))
        (let* ((xv (cadr body))
               (guard (and terms `(and ,@terms)))
               (key (zs-key kind args xv (nth 2 p) (nth 3 p)))
               (old (zs-alias (zs-lookup key (nth 4 p) wrld) wrld)))
          (pprogn
           (if old
               (acl2::warning$ ctx "Zq"
                               "~x0 is the same set as ~x1, up to renaming of ~
                                variables.  Sets with that formula will now ~
                                become calls of ~x0 instead of ~x1."
                               name old)
             state)
           (value (append (nth 5 p)
                          (if (eq kind :zsub)
                              `((zsub-define ,inner ,args ,xv ,(nth 0 p)
                                             ,(nth 1 p) ,guard))
                            (zimg-events inner args xv (nth 0 p) (nth 1 p)
                                         (nth 2 p) (nth 3 p) guard))
                          `((table zq-display-table ',inner
                                   '(,args ,kind ,xv (,(nth 2 p) ,(nth 3 p))))
                            (,(if disable 'defund 'defun) ,name ,args ,@dcls
                             (,inner ,@args))
                            (table zs-alias-table ',inner ',name))))))))))

(defun defunz-events (name args dcls body opts disable ctx state)

; If body is a quantifier at the top (with or without quantifiers inside it),
; name itself is the defun-sk (with def::un-skd, so it is registered with
; coi), the quantifiers inside are elaborated into generated functions as
; usual, and name is entered in zq-table.  If its
; formula is already there, for an earlier function, name replaces that
; function in the table, with a warning: later quantifiers with that formula
; become calls of name, the function defined last.  Otherwise name is defined
; by defun, with the quantifiers in body elaborated.

  (declare (xargs :mode :program :stobjs state))
  (let* ((wrld (w state))
         (items (zq-dcl-items dcls))
         (verify (zq-verify-p items wrld)))
    (cond
     ((not (keyword-value-listp opts))
      (er soft ctx
          "After the body of ~x0, only keyword options are allowed, but ~x1 ~
           is not a list of keyword options."
          name opts))
     ((zq-binder-calls-p body (list name))
      (er soft ctx
          "~x0 calls itself inside a quantifier or set-builder.  The function ~
           generated for that quantifier or set would have to be mutually ~
           recursive with ~x0, which ACL2 does not allow."
          name))
     ((quant-form-p body)
      (if (not (subsetp-eq (evens opts)
                           (cons :skolemize *zq-defun-sk-options*)))
          (er soft ctx
              "The options allowed when the body is a quantifier at the top ~
               are ~&0, but ~x1 has ~x2."
              (cons :skolemize *zq-defun-sk-options*) name opts)
        (let ((kind (car body))
              (bound (quant-bound-vars body)))
          (er-let* ((r (elab-q (caddr body) nil verify ctx wrld state)))
            (let ((body-new (nth 0 r))
                  (body-ph (nth 1 r))
                  (events (nth 3 r)))
              (er-let* ((tbody-ph (acl2::translate body-ph t nil t ctx wrld
                                                   state)))
                (let* ((key (zq-key kind bound args
                                    (placeholders-to-calls tbody-ph)))
                       (old (zq-lookup key (nth 2 r) nil wrld))
                       (new-dcls
                        (and dcls
                             `((declare ,@(zq-strip-items items)
                                        (xargs :verify-guards nil))))))
                  (pprogn
                   (if old
                       (acl2::warning$ ctx "Zq"
                                       "~x0 has the same formula as ~x1, ~
                                        up to renaming of variables.  ~
                                        Quantifiers with that formula will ~
                                        now become calls of ~x0 instead of ~
                                        ~x1."
                                       name old)
                     state)
                   (value (append events
                                  (zq-quant-events
                                   name args kind bound body-new key new-dcls
                                   opts
                                   (and verify
                                        (zq-verify-guards-event name items))
                                   nil)))))))))))
     (opts
      (er soft ctx
          "Options after the body are allowed only when the body is a ~
           quantifier at the top, but ~x0 has ~x1."
          name opts))
     ((zsub-form-p body)
      (defunz-set-events name args dcls body :zsub disable ctx wrld state))
     ((zimg-form-p body)
      (defunz-set-events name args dcls body :zimg disable ctx wrld state))
     (t
      (er-let* ((pr (elab-quantifiers body verify ctx state)))
        (value (append (cdr pr)
                       `((,(if disable 'defund 'defun)
                          ,name ,args ,@dcls ,(car pr))))))))))

(defun defunz-fn (name args rest disable ctx state)
  (declare (xargs :mode :program :stobjs state))
  (mv-let (dcls body opts)
    (zq-split-defunz rest)
    (defunz-events name args dcls body opts disable ctx state)))

(defmacro defunz (name args &rest rest)

; (defunz name args dcl ... dcl body option ... option)

  `(make-event
    (er-let* ((evs (defunz-fn ',name ',args ',rest nil 'defunz state)))
      (value (cons 'progn evs)))))

(defmacro defundz (name args &rest rest)
  `(make-event
    (er-let* ((evs (defunz-fn ',name ',args ',rest t 'defundz state)))
      (value (cons 'progn evs)))))

(defun mutual-recursionz-defs (forms names pending ctx wrld state)

  (declare (xargs :mode :program :stobjs state))
  (if (endp forms)
      (value (list nil pending nil))
    (let ((form (car forms)))
      (case-match form
        ((macro name args . rest)
         (mv-let (dcls body opts)
           (zq-split-defunz rest)
           (cond
            ((not (member-eq macro '(defunz defundz)))
             (er soft ctx
                 "Each form of mutual-recursionz must be a call of defunz or ~
                  defundz, but ~x0 is not."
                 form))
            (opts
             (er soft ctx
                 "Options after the body are not allowed in ~
                  mutual-recursionz, but ~x0 has ~x1."
                 name opts))
            ((or (quant-form-p body) (zsub-form-p body) (zimg-form-p body))
             (er soft ctx
                 "The body of ~x0 is a quantifier or set-builder at the top, ~
                  which mutual-recursionz does not allow, since ~x0 would be ~
                  a defun-sk or a set."
                 name))
            ((zq-binder-calls-p body names)
             (er soft ctx
                 "~x0 calls one of ~&1 inside a quantifier or set-builder.  ~
                  The function generated for that quantifier or set would ~
                  have to be in the mutual recursion, which ACL2 does not ~
                  allow."
                 name names))
            (t
             (er-let* ((r (elab-q body pending
                                  (zq-verify-p (zq-dcl-items dcls) wrld)
                                  ctx wrld state))
                       (more (mutual-recursionz-defs (cdr forms) names
                                                     (nth 2 r) ctx wrld
                                                     state)))
               (value
                (list (cons `(,(if (eq macro 'defundz) 'defund 'defun)
                              ,name ,args ,@dcls ,(nth 0 r))
                            (nth 0 more))
                      (nth 1 more)
                      (append (nth 3 r) (nth 2 more)))))))))
        (& (er soft ctx
               "Each form of mutual-recursionz must be a call of defunz or ~
                defundz, but ~x0 is not."
               form))))))

(defmacro mutual-recursionz (&rest forms)
  `(make-event
    (er-let* ((r (mutual-recursionz-defs ',forms
                                         ',(strip-cadrs forms)
                                         nil 'mutual-recursionz (w state)
                                         state)))
      (value `(progn ,@(nth 2 r)
                     (mutual-recursion ,@(nth 0 r)))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
;;; Primitives
;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Here we introduce our formalization of ZFG (ZF plus Global Choice), except
; for the axiom schemes of Comprehension and (our version of) Replacement,
; which come later (see zsub and zfn).

(encapsulate
  (((zfc) => *)        ; See below.
   ((in * *) => *)     ; (in a x) <=> a \in x
   ((pair * *) => *)   ; (pair x y) = {x,y}
   ((min-in *) => *)   ; (min-in x) \in x and (min-in x) does not intersect x
                       ;   [So min-in witnesses the ZF Axiom of Regularity, but
                       ;    does so uniformly, which gives us Global Choice.
                       ;    See min-in-1 (for non-empty sets), and min-in-2.]
   ((union *) => *)    ; (union x) = union of {a: a \in x}
   ((omega) => *)      ; the set of natural numbers
   ((powerset *) => *) ; (powerset x) is the set of all subsets of x
   )

(local (defun zfc ()

; This predicate will serve as a hypothesis of many axioms and theorems.  Its
; local witness is nil so that the axioms exported here are provable
; (trivially).  A metatheoretic argument, essentially interpreting the ACL2
; primitives and "good" objects into set theory, shows how we can view zfc as
; being true.

         nil))

; The local values are what we imagine our functions returning when (zfc) is
; false.

(local (defun in (x y)
         (declare (ignore x y)
                  (xargs :guard t))
         nil))
(local (defun pair (x y)
         (declare (ignore x y)
                  (xargs :guard t))
         nil))
(local (defun min-in (x)
         (declare (ignore x)
                  (xargs :guard t))
         0))
(local (defun union (x)
         (declare (ignore x)
                  (xargs :guard t))
         nil))
(local (defun omega ()
         (declare (xargs :guard t))
         nil))
(local (defun powerset (x)
         (declare (ignore x)
                  (xargs :guard t))
         nil))

(defthm booleanp-in
  (booleanp (in x y))
  :rule-classes :type-prescription)

(defunz subset (x y)
  (forall a (implies (in a x)
                     (in a y))))

; Axiom of Extensionality: Two sets are equal iff they have the same elements.
(defthmdz extensionality
  (equal (equal x y)
         (and (subset x y)
              (subset y x))))

; We avoid errors due to guard verification depending on local events.
; This event is local to the surrounding encapsulate.
(set-verify-guards-eagerness 0)

(defunz singleton (x) ; {x} = {x,x}
  (pair x x))

(defunz union2 (x y) ; x U y = U{x,y}
  (union (pair x y)))

(defthmz min-in-1
; Regularity and global choice, part 1: (min z) is in z if z is non-empty.
  (equal (in (min-in z) z)
         (not (equal z 0))))

(defthmz min-in-2
; Regularity and global choice, part 2: intersection of z and (min z) is
; empty.
  (implies (in a z)
           (not (in a (min-in z)))))

(defthm min-in-0 ; default
  (equal (min-in 0)
         0))

(defthmz in-pair
  (equal (in a (pair x y))
         (or (equal a x)
             (equal a y))))

(defthmz in-union
  (equal (in a (union x))
         (exists y (and (in a y)
                        (in y x)))))

(defthmz infinity
  (equal (in n (omega))
         (natp n)))

(defthmz in-powerset
  (equal (in a (powerset x))
         (subset a x)))

; Embedding of ACL2 data types into the set-theoretic universe:

(defthm 0-is-emptyset ; 0 = {}
  (not (in a 0)))

(defthmdz n+1-as-union2 ; n+1 = n U {n}
  (implies (natp n)
           (equal (+ 1 n)
                  (union2 n (singleton n)))))

(defthmdz cons-as-ordered-pair

; This is based on the classic ZF definition of an ordered pair, i.e.,
; <x,y> = {{x},{x,y}}.  Cons is the ordered-pair operation.

  (equal (cons x y)
         (pair (singleton x)
               (pair x y))))

(defunz insert (x s) ; {x} U s
  (union2 (singleton x) s))

(defunz ztriple (y z) ; {0,y,z}
  (declare (xargs :guard (and (posp y)
                              (not (natp z)))))
  (insert 0 (pair y z)))

(defunz negative-int-as-ztriple (x)
  (declare (xargs :guard (and (integerp x)
                              (< x 0))))
  (ztriple 1 (cons (- x) 0)))

(defunz integer-as-ztriple (x)
  (declare (xargs :guard (integerp x)))
  (if (< x 0)
      (negative-int-as-ztriple x)
    x))

(defunz numerator-as-ztriple (x)
  (declare (xargs :guard (rationalp x)))
  (integer-as-ztriple (numerator x)))

(defunz ratio-as-ztriple (x)
  (declare (xargs :guard (and (rationalp x)
                              (not (integerp x)))))
  (ztriple 2 (cons (numerator-as-ztriple x) (denominator x))))

(defunz rational-as-ztriple (x)
  (declare (xargs :guard (rationalp x)))
  (if (integerp x)
      (integer-as-ztriple x)
    (ratio-as-ztriple x)))

(defunz complex-as-ztriple (x)
  (declare (xargs :guard (and (complex-rationalp x)
                              (not (rationalp x)))))
  (ztriple 3 (cons (rational-as-ztriple (realpart x))
                   (rational-as-ztriple (imagpart x)))))

(defunz character-as-ztriple (x)
  (declare (xargs :guard (characterp x)))
  (ztriple 4 (cons (char-code x) 0)))

(defunz string-as-ztriple (x)
  (declare (xargs :guard (stringp x)))
  (ztriple 5 (cons (make-listp0 (coerce x 'list)) 0)))

(defunz symbol-as-ztriple (x)
  (declare (xargs :guard (symbolp x)))
  (ztriple 6 (cons (string-as-ztriple (symbol-package-name x))
                   (string-as-ztriple (symbol-name x)))))

(defthmz negative-int-as-ztriple-identity
  (implies (and (integerp x)
                (< x 0))
           (equal (negative-int-as-ztriple x)
                  x)))

(defthmz integer-as-ztriple-identity
  (implies (integerp x)
           (equal (integer-as-ztriple x)
                  x)))

(defthmz ratio-as-ztriple-identity
  (implies (and (rationalp x)
                (not (integerp x)))
           (equal (ratio-as-ztriple x)
                  x)))

(defthmz rational-as-ztriple-identity
  (implies (rationalp x)
           (equal (rational-as-ztriple x)
                  x)))

(defthmz complex-as-ztriple-identity
  (implies (and (complex-rationalp x)
                (not (rationalp x)))
           (equal (complex-as-ztriple x)
                  x)))

(defthmz character-as-ztriple-identity
  (implies (characterp x)
           (equal (character-as-ztriple x)
                  x)))

(defthmz string-as-ztriple-identity
  (implies (stringp x)
           (equal (string-as-ztriple x)
                  x)))

(defthmz symbol-as-ztriple-identity
  (implies (symbolp x)
           (equal (symbol-as-ztriple x)
                  x)))
)

(verify-guards union2)
(verify-guards singleton)
(verify-guards subset)
(verify-guards insert)
(verify-guards ztriple)
(verify-guards negative-int-as-ztriple)
(verify-guards integer-as-ztriple)
(verify-guards numerator-as-ztriple)
(verify-guards ratio-as-ztriple)
(verify-guards rational-as-ztriple)
(verify-guards complex-as-ztriple)
(verify-guards character-as-ztriple)
(verify-guards string-as-ztriple)
(verify-guards symbol-as-ztriple)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
;;; Scheme implementations:
;;;   zsub (implementing Comprehension)
;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defun check-zsub-fn (name args x s u ctx state)
  (declare (xargs :stobjs state :guard (error1-state-p state))
           (ignore s u))
  (cond
   ((not (symbolp name))
    (er soft ctx
        "The first argument of ~x0 must be a symbol, but ~x1 is not."
        'check-zsub name))
   ((not (and (symbol-listp args)
              (no-duplicatesp-eq args)))
    (er soft ctx
        "The second argument of ~x0 must be a duplicates-free list of symbols ~
         but ~x1 is not."
        'check-zsub args))
   ((not (symbolp x))
    (er soft ctx
        "The third argument of ~x0 must be a symbol, but ~x1 is not."
        'check-zsub x))
   ((member-eq x args)
    (er soft ctx
        "The third argument of ~x0 must not be a member of the second ~
         argument, but ~x1 is a member of ~x2."
        'check-zsub x args))
   (t (value nil))))

(defmacro check-zsub (name args x s u)
  `(make-event
    (er-progn (check-zsub-fn ',name ',args ',x ',s ',u 'check-zsub state)
              (value '(value-triple nil)))
    :on-behalf-of :quiet
    :check-expansion t
    :expansion? (value-triple nil)))

(defun zsub-form-and-prop (name args x s u guard)
  (declare (xargs :guard t))
  (let* ((name$prop (and (symbolp name)
                         (suffix-symbol "$PROP" name)))
         (name$comprehension (and (symbolp name)
                                  (packn (list name '$comprehension)))))
    (mv `(encapsulate
           (((,name$prop) => *)
            ((,name ,@(make-list (len args) :initial-element '*)) => *
             :formals ,args
             ,@(and guard `(:guard ,guard))))
           (check-zsub ,name ,args ,x ,s ,u)
           (local (defun ,name$prop ()
                    nil))
           (local (defun-nx ,name ,args

; We check that all free variables of a are among args, as are all free
; variables of u other than x.  We also check that x does not occur free in a.
; Note that we use defun-nx in case u is not well-formed with respect to
; multiple-value checking.  We take advantage of this use of defun-nx in
; examples involving mv near the end of zify.lisp.

                    (declare (ignorable . ,args))
                    (list (check-vars-not-free (,x) ,s)
                          (let ((,x 0))
                            (declare (ignorable ,x))
                            ,u))))
           (defthm ,name$comprehension
             (implies (force (,name$prop))
                      (equal (in ,x (,name . ,args))
                             (and (in ,x ,s)
                                  ,u)))))
        name$prop)))

(defmacro zsub-define (name args x s u guard &key verbose)

; We introduce a set for {x \in s: u}.

; Name is the name of a new function symbol.  X is a variable; s and u are
; untranslated terms; and args is a true list of distinct variables containing
; all the free variables of s and u except not including x.  We want to
; introduce a function f such that:

; x \in (name . args) <=> u & x \in s.

; We require that x not be free in a; otherwise the equivalence above is not as
; intended.  Of course we could in principle replace that prohibition by
; renaming x in s, but that would be awkward since s is an untranslated term.

  (declare (xargs :guard t))
  (mv-let (form prop)
    (zsub-form-and-prop name args x s u guard)
    (let ((ev `(progn ,form
                      (table zfc-table ',prop
                             '(zsub ,name ,args ,x ,s ,u ,guard))
                      (value-triple ',name))))
      (cond (verbose ev)
            (t `(with-output :off (:other-than error) :gag-mode nil
                  ,ev))))))

(defun zimg-form-and-prop (name args x a term guard)
  (declare (xargs :mode :program))
  (let* ((name$prop (suffix-symbol "$PROP" name))
         (name$replacement (packn (list name '$replacement)))
         (name$member (packn (list name '$member)))
         (y (zimg-y x args)))
    (mv `(encapsulate
           (((,name$prop) => *)
            ((,name ,@(make-list (len args) :initial-element '*)) => *
             :formals ,args
             ,@(and guard `(:guard ,guard))))
           (local (defun ,name$prop ()
                    nil))
           (local (defun-nx ,name ,args
                    (declare (ignorable . ,args))
                    (list (check-vars-not-free (,x) ,a)
                          (let ((,x 0))
                            (declare (ignorable ,x))
                            ,term))))
           (defthm ,name$replacement
             (implies (force (,name$prop))
                      (equal (in ,y (,name . ,args))
                             (,(zimg-exists-name name) ,y . ,args))))
           (defthm ,name$member
             (implies (and (in ,x ,a)
                           (force (,name$prop)))
                      (in ,term (,name . ,args)))))
        name$prop)))

(defun zimg-exists-ok (name args x a term wrld)

  (declare (xargs :mode :program))
  (let* ((y (zimg-y x args))
         (qargs (cons y args)))
    (mv-let (erp tbody)
      (acl2::translate-cmp `(and (in ,x ,a) (equal ,y ,term)) t nil t
                           'zimg-exists-ok wrld
                           (acl2::default-state-vars nil))
      (let ((pair (and (not erp)
                       (assoc-equal (zq-key 'exists (list x) qargs tbody)
                                    (table-alist 'zq-table wrld)))))
        (and pair
             (eq (nth 0 (cdr pair)) (zimg-exists-name name))
             (equal (nth 1 (cdr pair)) qargs))))))

(defmacro zimg-define (name args x a term guard)
  (mv-let (form prop)
    (zimg-form-and-prop name args x a term guard)
    `(with-output :off (:other-than error) :gag-mode nil
       (progn ,form
              (table zfc-table ',prop
                     '(zimg ,name ,args ,x ,a ,term ,guard))
              (value-triple ',name)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
;;; Zfc-table
;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defun all-props-calls-present-p (props-calls alist)
  (declare (xargs :guard (true-listp props-calls)))
  (cond ((endp props-calls) t)
        (t (let* ((prop-call (car props-calls))
                  (prop (case-match prop-call
                          ((prop) prop)
                          (('force (prop)) prop)
                          (& nil))))
             (and prop
                  (hons-assoc-equal prop alist)
                  (all-props-calls-present-p (cdr props-calls) alist))))))

(defun immediately-encapsulated-in-pass-2-p (fn wrld)
  (declare (xargs :mode :program))
  (let ((embedded-event-lst (acl2::global-val 'acl2::embedded-event-lst wrld)))
    (and (eq (car (car embedded-event-lst)) 'acl2::encapsulate)
         (assoc-eq fn (cadr (car embedded-event-lst)))

; See encapsulate-pass-2 in the ACL2 sources, where a comment in the call of
; process-embedded-events explains the following test to see whether the
; immediately enclosing encapsulate event is in pass 2.

         (cddr (car embedded-event-lst)))))

(defun zfc-table-guard (val key world)
  (declare (xargs :mode :program ; because of get-event
                  :guard t))
  (cond
   ((eq val t) (eq key 'zfc))
   ((not (assoc-eq 'zfc (table-alist 'zfc-table world)))
; The key, zfc, must be present before adding other props.  It's not completely
; clear that this is necessary, but since we add that key immediately after
; creating the table, this seems like a harmless check that perhaps supports
; the foundations of zfc integration with ACL2.
    nil)
   ((immediately-encapsulated-in-pass-2-p key world)
    t)
   (t (case-match val
        (('zsub name args x a u guard)
         (mv-let (form prop)
           (zsub-form-and-prop name args x a u guard)
           (and (eq key prop)
                (equal form (get-event name world)))))
        (('zimg name args x a term guard)
         (mv-let (form prop)
           (zimg-form-and-prop name args x a term guard)
           (and (eq key prop)
                (equal form (get-event name world))
                (zimg-exists-ok name args x a term world))))

        (('and . props-calls)
         (let ((ev (get-event key world)))
           (case-match ev
             (('defun !key ()
                ('declare ('xargs :guard t))
                ('and . !props-calls))
              (all-props-calls-present-p props-calls
                                         (table-alist 'zfc-table world)))
             (& nil))))
        (& nil)))))

(table zfc-table nil nil

; This table stores pairs (prop . just) where prop is a zero-ary predicate that
; holds in the ZFC/ACL2 universe and just is the justification for that claim.
; When prop is zfc, just is t; zfc is essentially built-in to hold.  Otherwise
; just is an expression that is evaluated in the table guard so as to justify
; that claim; see zfc-table-guard.

       :guard (acl2::strict-table-guard (zfc-table-guard val key world)))

(table zfc-table 'zfc t)

(defmacro extend-zfc-table (prop &rest props)

; Extend the zfc table by introducing prop as an abbreviation for the forced
; props.

  (let ((props-calls (force-props props)))
    `(progn (defun ,prop ()
              (declare (xargs :guard t))
              (and ,@props-calls))
            (in-theory (disable (:e ,prop)))
            (table zfc-table
                   ',prop
                   '(and ,@props-calls)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
;;; Set Ops
;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defthmz in-union2
  (equal (in x (union2 a b))
         (or (in x a) (in x b)))
  :hints ((witness a b)))

(in-theory (disable union2))

(defunz inter (s)
  (zsub x (union s) (forall y (implies (in y s) (in x y)))))

(defthmz in-inter
  (equal (in x (inter s))
         (and (not (equal s 0))
              (forall y (implies (in y s) (in x y)))))
  :hints ((witness (min-in s))))

(in-theory (disable inter))

(defun inter2 (x y)
  (inter (pair x y)))

(defthmz pair-not-0
  (not (equal (pair a b) 0))
  :hints (("Goal" :in-theory (enable extensionality))
          (witness a)))

(defthmz in-inter2
  (equal (in x (inter2 a b))
         (and (in x a) (in x b)))
  :hints ((witness a b)))

(in-theory (disable inter2))

(defunz diff (x y)
  (zsub z x (not (in z y))))

(in-theory (disable diff))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
;;; Relation & Function
;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defunz cartesian (a b)
  (union (zimg x a (zimg y b (cons x y)))))

(defthmz in-cartesian
  (equal (in x (cartesian a b))
         (and (consp x)
              (in (car x) a)
              (in (cdr x) b)))
  :hints ((witness (zimg y b (cons (car x) y)) (cdr x))))

(in-theory (disable cartesian))

(defunz relationp (r)
  (forall p
    (implies (in p r)
             (consp p))))

(defthmdz in-relationp
  (implies (and (relationp r) (in x r))
           (consp x))
  :hints ((witness x))
  :rule-classes :forward-chaining)

(in-theory (disable relationp))

(defunz dom (r)
  (zimg p (zsub q r (consp q)) (car p)))

(defthmz in-dom-implies-in-cons-lemma
  (implies (and (consp p) (in p r))
           (exists y (in (cons (car p) y) r)))
  :hints ((witness (cdr p))))

(defthmz in-dom-implies-in-cons
  (implies (in x (dom r))
           (exists y (in (cons x y) r))))

(defthmz in-cons-implies-in-dom
  (implies (in (cons x y) r)
           (in x (dom r)))
  :hints ((witness (cons x y))))

(defthmdz in-dom
  (equal (in x (dom r))
         (exists y (in (cons x y) r)))
  :hints (("Goal" :in-theory (disable dom)
                  :cases ((in x (dom r))))))

(in-theory (disable dom))

(defunz ran (r)
  (zimg p (zsub q r (consp q)) (cdr p)))

(defthmz in-ran-implies-in-cons-lemma
  (implies (and (consp p) (in p r))
           (exists x (in (cons x (cdr p)) r)))
  :hints ((witness (car p))))

(defthmz in-ran-implies-in-cons
  (implies (in y (ran r))
           (exists x (in (cons x y) r))))

(defthmz in-cons-implies-in-ran
  (implies (in (cons x y) r)
           (in y (ran r)))
  :hints ((witness (cons x y))))

(defthmdz in-ran
  (equal (in y (ran r))
         (exists x (in (cons x y) r)))
  :hints (("Goal" :in-theory (disable ran)
                  :cases ((in y (ran r))))))

(in-theory (disable ran))

(defunz inverse (r)
  (zimg p (zsub q r (consp q)) (cons (cdr p) (car p))))

(defthmz in-inverse
  (equal (in x (inverse r))
         (and (consp x)
              (in (cons (cdr x) (car x)) r)))
  :hints ((witness (cons (cdr x) (car x)))))

(in-theory (disable inverse))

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
  :hints (("Goal" :use apply-choice)
          (witness y)))

(in-theory (disable apply))

(defthmdz in-funp
  (implies (funp f)
           (equal (in p f)
                  (and (consp p)
                       (in (car p) (dom f))
                       (equal (cdr p) (apply f (car p))))))
  :hints (("Goal" :in-theory (enable in-dom))
          (witness (:tuple (car p)
                           (cdr p)
                           (apply f (car p)))
                   p)))

(in-theory (disable funp maps))

(defunz restrict (f c)
  (zsub p f (and (consp p) (in (car p) c))))

(in-theory (disable restrict))

(defunz ran-restrict (f c)
  (ran (restrict f c)))

(defthmz in-ran-restrict-implies-in-cons-lemma
  (implies (and (in x c) (in (cons x y) f))
           (exists z (and (in z c) (in (cons z y) f))))
  :hints ((witness x)))

(defthmz in-ran-restrict-implies-in-cons
  (implies (in y (ran-restrict f c))
           (exists x (and (in x c)
                          (in (cons x y) f))))
  :hints (("Goal" :in-theory (enable in-ran restrict))))

(defthmz in-cons-implies-in-ran-restrict
  (implies (and (in x c) (in (cons x y) f))
           (in y (ran-restrict f c)))
  :hints (("Goal" :in-theory (enable in-ran restrict))
          (witness x)))

(defthmz in-ran-restrict
  (equal (in y (ran-restrict f c))
         (exists x (and (in x c) (in (cons x y) f))))
  :hints (("Goal" :in-theory (disable ran-restrict)
                  :cases ((in y (ran-restrict f c))))))

(in-theory (disable ran-restrict))

(defun injectivep (f)
  (and (funp f) (funp (inverse f))))

(in-theory (disable injectivep))

(defun bijectivep (f a b)
  (and (injectivep f)
       (equal (dom f) a)
       (equal (ran f) b)))

(in-theory (disable bijectivep))

(defunz transitive-on (a r)
  (forall (x y z)
    (implies (and (in x a) (in y a) (in z a)
                  (in (cons x y) r)
                  (in (cons y z) r))
             (in (cons x z) r))))

(in-theory (disable transitive-on))

(defunz trichotomy-on (a r)
  (forall (x y)
    (implies (and (in x a) (in y a))
             (or (in (cons x y) r)
                 (in (cons y x) r)
                 (equal x y)))))

(in-theory (disable trichotomy-on))

(defunz irreflexive-on (a r)
  (forall x (implies (in x a) (not (in (cons x x) r)))))

(in-theory (disable irreflexive-on))

(defunz total-order-on (a r)
  (and (transitive-on a r)
       (trichotomy-on a r)
       (irreflexive-on a r)))

(in-theory (disable total-order-on))

; f is order-preserving in a on R and S
; := forall x, y. xRy <=> (f x)S(f y)
(defunz order-preserving (f a r s)
  (forall (x y)
    (implies (and (in x a) (in y a))
             (equal (in (cons x y) r)
                    (in (cons (apply f x)
                              (apply f y))
                        s)))))

(in-theory (disable order-preserving))

(defunz isomorphic (a r b s)
  (exists f
    (and (bijectivep f a b)
         (order-preserving f a r s))))

(in-theory (disable isomorphic))

(defunz leastp (x a r)
  (and (in x a)
       (forall y (implies (and (in y a) (not (equal x y)))
                          (in (cons x y) r)))))

(in-theory (disable leastp))

(defunz well-order-on (a r)
  (and (total-order-on a r)
       (forall b
         (implies (subset b a)
                  (exists x (leastp x b r))))))

(in-theory (disable well-order-on))

(defunz pred (a x r)
  (zsub y a (in (cons y x) r)))
    
(in-theory (disable pred))

;; Kunen's lemma 6.1   
(defthmz well-order-implies-not-isomorphic-pred
  (implies (and (well-order-on a r)
                (in x a))
           (not (isomorphic a r
                            (pred a x r) r)))
  :hints ()
  :rule-classes nil)
