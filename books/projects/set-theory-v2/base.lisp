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

;;; Output.  The macros of this book (defunz, defthmz, and in other books
;;; definez, deftypez, zify, ...) print the events they generate as ACL2
;;; prints them, with their proofs, warnings and summaries, and hide only the
;;; system events: the make-event and progn wrappers, tables, check-props.
;;; A macro runs under (with-output :off (event summary) :stack :push ...),
;;; which hides the wrappers; each event it generates is then either under
;;; (with-output :stack :pop ...), with the output it would have on its own,
;;; or, for a system event, under (with-output :off :all ...).  With
;;; (table zq-settings :verbose t), the wrappers print too.

(defun zq-output-wrap (ev)
  (declare (xargs :mode :program))
  (cond ((and (consp ev) (eq (car ev) 'local))
         `(local ,(zq-output-wrap (cadr ev))))
        ((and (consp ev)
              (member-eq (car ev)
                         '(table value-triple check-props zq-show-theorems)))
         `(with-output :off :all ,ev))
        (t `(with-output :stack :pop ,ev))))

(defun zq-output-wrap-lst (evs)
  (declare (xargs :mode :program))
  (if (endp evs)
      nil
    (cons (zq-output-wrap (car evs)) (zq-output-wrap-lst (cdr evs)))))

(defun zq-output-progn (evs wrld)
  (declare (xargs :mode :program))
  (if (zq-verbose-p wrld)
      `(with-output :stack :pop (progn ,@evs))
    `(progn ,@(zq-output-wrap-lst evs))))

(defmacro zq-quiet (form)

; Form computes, in a make-event, the list of events.

  `(with-output :off (event summary) :stack :push
     (make-event (er-let* ((evs ,form))
                   (value (zq-output-progn evs (w state)))))))

(defmacro zq-make-event (form)

; A make-event whose own summary is hidden; form computes the event.

  `(zq-quiet (er-let* ((ev ,form)) (value (list ev)))))

(defun thmz-final (ev)
  (declare (xargs :mode :program))
  (if (and (eq (car ev) 'progn)
           (consp (cadr ev))
           (eq (car (cadr ev)) 'check-props))
      (cdr ev)
    (list ev)))

(defun thmz-elaborate-event (event pos state)

; The events of a defthmz: the functions for its quantifiers, check-props, and
; the theorem.

  (declare (xargs :mode :program :stobjs state))
  (if (zq-has-quantifier (nth pos event))
      (er-let* ((pr (elab-quantifiers (nth pos event) nil
                                      (if (eq (car event) 'thmz)
                                          'thmz
                                        (cons (car event) (cadr event)))
                                      state)))
        (let ((event2 (update-nth pos (car pr) event)))
          (if (cdr pr)
              (value (append (cdr pr)
                             `((zq-quiet
                                (er-let* ((ev (thmz-props-event ',event2 ,pos
                                                                state)))
                                  (value (thmz-final ev)))))))
            (er-let* ((ev (thmz-props-event event2 pos state)))
              (value (thmz-final ev))))))
    (er-let* ((ev (thmz-props-event event pos state)))
      (value (thmz-final ev)))))

(defun thmz-quantifiers-fn (event)
  (declare (xargs :mode :program))
  (let ((pos (if (eq (car event) 'thmz) 1 2)))
    `(zq-quiet (thmz-elaborate-event ',event ,pos state))))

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

;;; Theorems that defunz generates for the user are printed after the
;;; definition, in quantifier notation, so that none is used without being
;;; seen.  The printing is done when the make-event is expanded, so it is not
;;; repeated when the book is included.

(defun zq-generated-theorem-names (name opts)
  (declare (xargs :mode :program))
  (let ((thm (and (keyword-value-listp opts)
                  (cadr (assoc-keyword :thm-name opts)))))
    (append (and thm (list thm))
            (list (packn-pos (list name '$set$comprehension) name)
                  (packn-pos (list name '$set$replacement) name)
                  (packn-pos (list name '$set$member) name)
                  (packn-pos (list name '-necc) name)
                  (packn-pos (list name '-suff) name)
                  (packn-pos (list name '$in) name)))))

(defun zq-show-theorems-1 (names wrld state)
  (declare (xargs :mode :program :stobjs state))
  (if (endp names)
      state
    (let ((formula (getpropc (car names) 'acl2::theorem nil wrld)))
      (pprogn
       (if formula
           (fms "~x0:~|~p1~|"
                (list (cons #\0 (car names))
                      (cons #\1 (acl2::untranslate formula t wrld)))
                *standard-co* state nil)
         state)
       (zq-show-theorems-1 (cdr names) wrld state)))))

(defun zq-show-theorems-fn (name names state)
  (declare (xargs :mode :program :stobjs state))
  (let* ((wrld (w state))
         (present (acl2::loop$ for n in names
                               when (getpropc n 'acl2::theorem nil wrld)
                               collect n)))
    (pprogn
     (if present
         (pprogn (fms "Theorems generated for ~x0:~|" (list (cons #\0 name))
                      *standard-co* state nil)
                 (zq-show-theorems-1 present wrld state))
       state)
     (value '(value-triple :invisible)))))

(defmacro zq-show-theorems (name names)
  `(make-event (zq-show-theorems-fn ',name ',names state)))

;;; A function whose ancestors include a constrained function cannot be
;;; evaluated: its executable counterpart reaches the constrained function and
;;; ACL2 leaves the ground call in a hidden comment, which blocks every rule.
;;; So defunz disables the executable counterpart of such a function.

(defun zq-constrained-ancestor-p (name wrld)
  (declare (xargs :mode :program))
  (acl2::loop$ for f in (acl2::instantiable-ancestors (list name) wrld nil)
               thereis (getpropc f 'acl2::constrainedp nil wrld)))

(defun zq-disable-executable-fn (name state)
  (declare (xargs :mode :program :stobjs state))
  (value (if (and (acl2::function-symbolp name (w state))
                  (zq-constrained-ancestor-p name (w state)))
             `(in-theory (disable (:e ,name)))
           '(value-triple :invisible))))

(defmacro zq-disable-executable (name)
  `(zq-make-event (zq-disable-executable-fn ',name state)))

(defun zq-remove-keyword (key opts)
  (declare (xargs :mode :program))
  (cond ((or (endp opts) (endp (cdr opts))) opts)
        ((eq (car opts) key) (zq-remove-keyword key (cddr opts)))
        (t (list* (car opts) (cadr opts)
                  (zq-remove-keyword key (cddr opts))))))

(defun defunz-fn (name args rest disable ctx state)

; Option :gen-in t, for a body that is not a quantifier at the top, adds
; (gen-in name) after the definition, with name enabled for it: a
; rule name$in for membership in name, proved by quant-rewrite.

  (declare (xargs :mode :program :stobjs state))
  (mv-let (dcls body opts)
    (zq-split-defunz rest)
    (let* ((tail (and (keyword-value-listp opts)
                      (assoc-keyword :gen-in opts)))
           (simplify (cadr tail))
           (opts (if tail (zq-remove-keyword :gen-in opts) opts))

; Option :gen-in-hints gives hints, as for defthm, for name$in (see gen-in).

           (hints-tail (and (keyword-value-listp opts)
                            (assoc-keyword :gen-in-hints opts)))
           (gen-in-hints (cadr hints-tail))
           (opts (if hints-tail
                     (zq-remove-keyword :gen-in-hints opts)
                   opts))

; Option :show-theorems nil omits the list of generated theorems, for macros
; such as definez that print their own list.

           (show-tail (and (keyword-value-listp opts)
                           (assoc-keyword :show-theorems opts)))
           (show (if show-tail (cadr show-tail) t))
           (opts (if show-tail (zq-remove-keyword :show-theorems opts) opts)))
      (cond
       ((and hints-tail (not simplify))
        (er soft ctx ":Gen-in-hints is for :gen-in t, which ~x0 does not have."
            name))
       ((and simplify (quant-form-p body))
        (er soft ctx
            "~x0 is a quantifier, not a set, so :gen-in does not apply to ~
             it."
            name))
       ((and simplify
             (not (getpropc 'gen-in 'acl2::macro-args nil
                            (w state))))
        (er soft ctx
            ":Gen-in needs the book quant-rewrite, which is not included."))
       (t
        (er-let* ((evs (defunz-events name args dcls body opts disable ctx
                         state)))
          (value (append evs
                         `((zq-disable-executable ,name))
                         (and simplify
                              `((encapsulate
                                  ()
                                  (local (in-theory (enable ,name)))
                                  (gen-in ,name
                                          ,@(and gen-in-hints
                                                 `(:hints ,gen-in-hints))))))
                         (and show
                              `((zq-show-theorems
                                 ,name ,(zq-generated-theorem-names
                                         name opts))))))))))))

(defmacro defunz (name args &rest rest)

; (defunz name args dcl ... dcl body option ... option)

  `(zq-quiet (defunz-fn ',name ',args ',rest nil '(defunz . ,name) state)))

(defmacro defundz (name args &rest rest)
  `(zq-quiet (defunz-fn ',name ',args ',rest t '(defundz . ,name) state)))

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
  `(zq-quiet
    (er-let* ((r (mutual-recursionz-defs ',forms
                                         ',(strip-cadrs forms)
                                         nil 'mutual-recursionz (w state)
                                         state)))
      (value `(,@(nth 2 r)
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

; The defunz calls above ran while the functions of the encapsulate still had
; their local definitions, so their executable counterparts, which now reach
; the constrained pair and union, are disabled here.

(in-theory (disable (:e subset) (:e singleton) (:e union2) (:e insert)
                    (:e ztriple) (:e negative-int-as-ztriple)
                    (:e integer-as-ztriple) (:e numerator-as-ztriple)
                    (:e ratio-as-ztriple) (:e rational-as-ztriple)
                    (:e complex-as-ztriple) (:e character-as-ztriple)
                    (:e string-as-ztriple) (:e symbol-as-ztriple)))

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
