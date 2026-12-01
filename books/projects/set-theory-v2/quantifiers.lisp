; License: A 3-clause BSD license.  See the LICENSE file distributed with ACL2.

; Quantifiers anywhere in a term, nested.
;
; Defun-sk accepts only one outermost quantifier.  Elab-quantifiers takes a
; term in which (forall vars body) and (exists vars body) may appear anywhere,
; nested, and returns
;
;   - the term with each quantified subterm replaced by a call of a generated
;     function, and
;   - the defun-sk events (with table events) that introduce those functions.
;
; Quantifiers are elaborated innermost first, so each generated defun-sk has
; one outermost quantifier and a quantifier-free body.  The arguments of a
; generated function are the free variables of its quantified subterm, in
; order of first occurrence; they are computed by translating the subterm, so
; macros and let are handled.
;
; Generated functions are shared: zq-table maps each quantified formula,
; normalized by renaming its variables to a fixed pattern, to its function.
; So two quantified formulas that are the same up to renaming of variables
; give calls of the same function.  For that reason the functions have
; neutral names, zq$1, zq$2, ....  A function defined with defunz whose body
; is a quantifier at the top, such as subset, is entered in the table too, so
; a later quantifier with the same formula becomes a call of it.  The table
; guard checks every entry against the event that introduced its function.
;
; The generated functions are introduced with defun-sk, with the definition
; and the -necc/-suff theorem disabled.  To prove a forall, or to use an
; exists hypothesis, expand the call (:expand); to use a forall or prove an
; exists, instantiate its -necc/-suff theorem (the witness hint).
;
; In proof output, calls of generated functions are printed as the quantified
; formulas they stand for (see "Display" below), so zq$n is normally not seen
; in goals and checkpoints.  The names do still appear in a few places, since
; zq$n are real functions and only the printing of terms is changed:
;
;   - in the summary of a proof, under Hint-events (for example
;     (:USE ZQ$1-SUFF));
;   - in values that ACL2 prints as data rather than as terms, for example the
;     result of (acl2::formula 'in-union nil (w state)), and in :pe of a
;     generated function;
;   - in the events that defunz, defthmz, defthmdz and thmz print when they
;     run, which include the defun-sk for each new zq$n.
;
; Each zq$n is a defun-sk for one quantified formula; :pe zq$n shows it, and
; zq-table and zq-display-table record which formula it stands for.

(in-package "ZF")

;;; Recognizing quantifiers

(defun quant-form-p (x)
  (declare (xargs :guard t))
  (and (consp x)
       (member-eq (car x) '(forall exists))
       (consp (cdr x))
       (consp (cddr x))
       (null (cdddr x))
       (or (and (symbolp (cadr x))
                (cadr x))
           (and (symbol-listp (cadr x))
                (consp (cadr x))
                (no-duplicatesp-eq (cadr x))))))

(defun quant-bound-vars (x)
  (declare (xargs :guard (quant-form-p x)))
  (if (symbolp (cadr x))
      (list (cadr x))
    (cadr x)))

;;; Variables of a translated term, in order of first occurrence.  ACL2
;;; lambdas are closed, so only their actuals contribute.

(mutual-recursion
 (defun term-vars-in-order (term acc)
   (declare (xargs :guard (and (pseudo-termp term)
                               (symbol-listp acc))
                   :verify-guards nil))
   (cond ((acl2::variablep term)
          (if (member-eq term acc) acc (append acc (list term))))
         ((acl2::fquotep term) acc)
         (t (term-list-vars-in-order (acl2::fargs term) acc))))
 (defun term-list-vars-in-order (terms acc)
   (declare (xargs :guard (and (pseudo-term-listp terms)
                               (symbol-listp acc))))
   (cond ((endp terms) acc)
         (t (term-list-vars-in-order
             (cdr terms)
             (term-vars-in-order (car terms) acc))))))

;;; Canonical form of a quantified formula, for sharing: free variables are
;;; renamed ZQ-F0, ZQ-F1, ... (in argument order) and bound variables ZQ-B0,
;;; ZQ-B1, ... (in the order given).

(defun zq-canonical-vars (prefix n vars)
  (declare (xargs :guard (and (symbolp prefix) (natp n) (true-listp vars))
                  :verify-guards nil))
  (cond ((endp vars) nil)
        (t (acons (car vars)
                  (packn-pos (list prefix n) 'zq-table)
                  (zq-canonical-vars prefix (1+ n) (cdr vars))))))

(defun zq-key (kind bound args tbody)

; Tbody is the translated body, with calls of the functions for its inner
; quantifiers.  The number of arguments is part of the key, since a function
; defined with defunz may have formals that do not occur in its body.

  (declare (xargs :mode :program))
  (let ((alist (append (zq-canonical-vars 'zq-f 0 args)
                       (zq-canonical-vars 'zq-b 0 bound))))
    (list kind (len bound) (len args) (acl2::sublis-var alist tbody))))

;;; While elaborating, an inner quantifier whose function does not exist yet is
;;; represented by (zq-placeholder 'name (list args ...)), which translates
;;; and keeps the variables.  Placeholders-to-calls then turns the translated
;;; term into the one with real calls (name args ...), so that a key is
;;; computed from the same term that the body of the function translates to,
;;; as the table guard recomputes it.

(defun zq-placeholder (name args)
  (declare (ignore name args)
           (xargs :guard t))
  nil)

(defun translated-list-elements (term)

; Term is the translation of (list x1 ... xn); return (x1 ... xn).

  (declare (xargs :mode :program))
  (if (and (consp term) (eq (car term) 'cons))
      (cons (cadr term) (translated-list-elements (caddr term)))
    nil))

(mutual-recursion
 (defun placeholders-to-calls (term)
   (declare (xargs :mode :program))
   (cond ((or (acl2::variablep term) (acl2::fquotep term)) term)
         ((and (eq (car term) 'zq-placeholder)
               (acl2::quotep (cadr term)))
          (cons (acl2::unquote (cadr term))
                (placeholders-to-calls-lst
                 (translated-list-elements (caddr term)))))
         ((consp (car term)) ; lambda
          (cons (list 'lambda (cadr (car term))
                      (placeholders-to-calls (caddr (car term))))
                (placeholders-to-calls-lst (cdr term))))
         (t (cons (car term) (placeholders-to-calls-lst (cdr term))))))
 (defun placeholders-to-calls-lst (terms)
   (declare (xargs :mode :program))
   (if (endp terms)
       nil
     (cons (placeholders-to-calls (car terms))
           (placeholders-to-calls-lst (cdr terms))))))

(defun zq-fresh-name (prefix n taken wrld)

; The first prefix followed by n, n >= 1, that is not already a function or
; macro, nor among the names taken by the current elaboration.

  (declare (xargs :mode :program))
  (let ((name (packn (list prefix n))))
    (if (or (member-eq name taken)
            (acl2::function-symbolp name wrld)
            (getpropc name 'acl2::macro-args nil wrld))
        (zq-fresh-name prefix (1+ n) taken wrld)
      name)))

(defun zq-name-prefix (ctx tag)

; The prefix of the names generated for quantifiers (tag :q) and sets (:s,
; :i).  When ctx is (macro . owner), as defunz and defthmz pass, the names are
; owner$q1, owner$s1, ..., so books that do not include each other do not
; generate the same name.  Otherwise zq$, zs$, zi$.

  (declare (xargs :mode :program))
  (if (and (consp ctx)
           (symbolp (cdr ctx))
           (cdr ctx))
      (packn-pos (list (cdr ctx) (case tag (:q "$Q") (:s "$S") (t "$I")))
                 (cdr ctx))
    (case tag (:q 'zq$) (:s 'zs$) (t 'zi$))))

(defun zsub-form-p (x)
  (declare (xargs :guard t))
  (and (true-listp x)
       (eql (len x) 4)
       (eq (car x) 'zsub)
       (acl2::legal-variablep (cadr x))))

(defun zimg-form-p (x)
  (declare (xargs :guard t))
  (and (true-listp x)
       (eql (len x) 4)
       (eq (car x) 'zimg)
       (acl2::legal-variablep (cadr x))))

(defun zs-key (tag args x ts tphi)
  (declare (xargs :mode :program))
  (let ((alist (append (zq-canonical-vars 'zq-f 0 args)
                       (list (cons x 'zq-b0)))))
    (list tag
          (len args)
          (acl2::sublis-var alist ts)
          (acl2::sublis-var alist tphi))))

(defun zs-entry-key (val wrld)

  (declare (xargs :mode :program))
  (case-match val
    ((tag & args x s u &)
     (mv-let (erp1 ts)
       (acl2::translate-cmp s t nil t 'zs-entry-key wrld
                            (acl2::default-state-vars nil))
       (mv-let (erp2 tu)
         (acl2::translate-cmp u t nil t 'zs-entry-key wrld
                              (acl2::default-state-vars nil))
         (and (not erp1)
              (not erp2)
              (member-eq tag '(zsub zimg))
              (zs-key (if (eq tag 'zsub) :zsub :zimg) args x ts tu)))))
    (& nil)))

(defun zs-lookup-table (key alist wrld)
  (declare (xargs :mode :program))
  (cond ((endp alist) nil)
        ((and (consp (car alist))
              (consp (cdar alist))
              (member-eq (car (cdar alist)) '(zsub zimg))
              (equal (zs-entry-key (cdar alist) wrld) key))
         (nth 1 (cdar alist)))
        (t (zs-lookup-table key (cdr alist) wrld))))

(defun zs-lookup (key pending wrld)

  (declare (xargs :mode :program))
  (or (cdr (assoc-equal key pending))
      (zs-lookup-table key (table-alist 'zfc-table wrld) wrld)))

(defun zs-alias-guard (key val wrld)

; Key -> val is accepted only if val is defined by a defun whose body is the
; call of key on val's formals.  So replacing a call of key by the same call of
; val does not change its meaning.

  (declare (xargs :mode :program))
  (and (symbolp key)
       (symbolp val)
       (acl2::function-symbolp key wrld)
       (acl2::function-symbolp val wrld)
       (let ((formals (acl2::formals val wrld)))
         (and (equal (acl2::formals key wrld) formals)
              (equal (acl2::body val nil wrld) (cons key formals))))))

(table zs-alias-table nil nil
       :guard (acl2::strict-table-guard (zs-alias-guard key val world)))

(defun zs-alias (name wrld)

; The function that sets with name's formula become calls of: the defunz
; whose body calls name, if there is one, else name.

  (declare (xargs :mode :program))
  (and name
       (let ((pair (assoc-eq name (table-alist 'zs-alias-table wrld))))
         (if pair (cdr pair) name))))

;;; The props of a term are those of its ancestors that are keys of zfc-table,
;;; and those that zq-fn-props-table records for its ancestors.  An entry
;;; fn -> props there says that the rules about fn hold under props, for a fn
;;; whose dependence on them is not visible in its ancestors.  For example, a
;;; set introduced as a Skolem witness, (name$type), whose existence was proved
;;; with the props of the set that witnesses it.  Props are only hypotheses,
;;; so an entry can only weaken the theorems that use it.

(table zq-fn-props-table nil nil
       :guard (and (symbolp key)
                   (acl2::function-symbolp key world)
                   (symbol-listp val)
                   (subsetp-eq val (strip-cars (table-alist 'zfc-table
                                                            world)))))

(defun zq-fn-props (fns alist)
  (declare (xargs :mode :program))
  (if (endp fns)
      nil
    (union-eq (cdr (assoc-eq (car fns) alist))
              (zq-fn-props (cdr fns) alist))))

(defun zq-theorem-props (term wrld)

  (declare (xargs :mode :program))
  (let ((keys (strip-cars (table-alist 'zfc-table wrld))))
    (and keys
         (let ((anc (acl2::instantiable-ancestors (acl2::all-fnnames term)
                                                   wrld nil)))
           (union-eq (intersection-eq keys anc)
                     (zq-fn-props anc (table-alist 'zq-fn-props-table
                                                   wrld)))))))

;;; The table guard.  As zfc-table-guard in base.lisp checks that an entry
;;; names the event that its macro would produce, an entry
;;;
;;;   key -> (name args kind bvars body dcls)
;;;
;;; is accepted only if
;;;
;;;   - key is the canonical key of the formula (kind bvars body) with
;;;     arguments args, recomputed here from the translation of body, and
;;;   - the event that introduced name-witness is exactly the encapsulate that
;;;     the defun-sk of defunz (zq-defun-sk-rest) produces.
;;;     That encapsulate defines name and proves its -suff (or -necc) theorem,
;;;     so name means exactly that formula.
;;;
;;; So no entry can map a quantified formula to a function that does not mean
;;; it.  The comparison is with ACL2's own defun-sk-fn.

(mutual-recursion
 (defun strip-with-output (x)

; Remove with-output wrappers, which the stored events do not have.

   (declare (xargs :mode :program))
   (cond ((atom x) x)
         ((eq (car x) 'with-output) (strip-with-output (car (last x))))
         (t (strip-with-output-lst x))))
 (defun strip-with-output-lst (x)
   (declare (xargs :mode :program))
   (if (atom x)
       x
     (cons (strip-with-output (car x)) (strip-with-output-lst (cdr x))))))

(mutual-recursion
 (defun find-witness-encapsulate (witness x)

; The encapsulate in x whose signature introduces witness.

   (declare (xargs :mode :program))
   (cond ((atom x) nil)
         ((and (eq (car x) 'encapsulate)
               (consp (cdr x))
               (consp (cadr x))
               (consp (car (cadr x)))
               (consp (car (car (cadr x))))
               (eq (car (car (car (cadr x)))) witness))
          x)
         (t (find-witness-encapsulate-lst witness x))))
 (defun find-witness-encapsulate-lst (witness x)
   (declare (xargs :mode :program))
   (if (atom x)
       nil
     (or (find-witness-encapsulate witness (car x))
         (find-witness-encapsulate-lst witness (cdr x))))))

(defconst *zq-defun-sk-options*
  '(:quant-ok :skolem-name :thm-name :rewrite :strengthen))

(defun zq-option (key opts)
  (declare (xargs :mode :program))
  (cadr (assoc-keyword key opts)))

(defun zq-witness-name (name opts)
  (declare (xargs :mode :program))
  (or (zq-option :skolem-name opts)
      (acl2::add-suffix name "-WITNESS")))

(defun zq-rekey (key val)
  (declare (xargs :mode :program))
  (and val (list key val)))

(defun zq-thm-name (name kind opts)
  (declare (xargs :mode :program))
  (or (zq-option :thm-name opts)
      (acl2::add-suffix name (if (eq kind 'exists) "-SUFF" "-NECC"))))

(defun zq-defun-sk-rest (name kind bvars body dcls opts)

; The arguments after name and args of the defun-sk that defunz submits.

  (declare (xargs :mode :program))
  `(,@dcls (,kind ,bvars ,body)
           ,@(zq-rekey :quant-ok (zq-option :quant-ok opts))
           :skolem-name ,(zq-witness-name name opts)
           :thm-name ,(zq-thm-name name kind opts)
           ,@(zq-rekey :rewrite (zq-option :rewrite opts))
           ,@(zq-rekey :strengthen (zq-option :strengthen opts))))

(defun zq-witness-event (name args kind bvars body dcls opts)

; The encapsulate introducing the witness of name that defun-sk produces.

  (declare (xargs :mode :program))
  (let ((rest (zq-defun-sk-rest name kind bvars body dcls opts)))
    (find-witness-encapsulate
     (zq-witness-name name opts)
     (strip-with-output
      (acl2::defun-sk-fn `(defun-sk ,name ,args ,@rest) name args rest)))))

(defun zq-options-p (opts)
  (declare (xargs :mode :program))
  (cond ((endp opts) (null opts))
        ((endp (cdr opts)) nil)
        (t (and (member-eq (car opts) *zq-defun-sk-options*)
                (zq-options-p (cddr opts))))))

(defun zq-table-guard (key val wrld)
  (declare (xargs :mode :program)) ; because of get-event
  (case-match val
    ((name args kind bvars body dcls opts)
     (and (symbolp name)
          name
          (symbol-listp args)
          (no-duplicatesp-eq args)
          (member-eq kind '(forall exists))
          (or (and (symbolp bvars) bvars)
              (and (symbol-listp bvars) (consp bvars)))
          (true-listp dcls)
          (zq-options-p opts)
          (let ((bound (if (symbolp bvars) (list bvars) bvars)))
            (mv-let (erp tbody)
              (acl2::translate-cmp body t nil t 'zq-table-guard wrld
                                   (acl2::default-state-vars nil))
              (and (not erp)
                   (equal key (zq-key kind bound args tbody))
                   (equal (zq-witness-event name args kind bvars body dcls
                                            opts)
                          (get-event (zq-witness-name name opts) wrld)))))))
    (& nil)))

(table zq-table nil nil
       :guard (acl2::strict-table-guard (zq-table-guard key val world)))

(defun zq-lookup (key pending verify wrld)
  (declare (xargs :mode :program))
  (or (cdr (assoc-equal key pending))
      (let ((name (car (cdr (assoc-equal key (table-alist 'zq-table wrld))))))
        (and name
             (or (not verify)
                 (equal (getpropc name 'acl2::guard acl2::*t* wrld)
                        acl2::*t*))
             name))))

;;; Display.  Generated functions should not show in proof output: a call
;;; (zq$n a1 ... ak) is printed as the quantified formula it stands for, with
;;; the arguments substituted.  Zq-display-table maps each generated function
;;; to (formals kind bound tbody).  This affects printing only (see :DOC
;;; user-defined-functions-table), not what is proved.
;;;
;;; A bound variable is renamed when it occurs in the arguments, so that it
;;; does not capture them: (zq$1 a y), where zq$1 is (exists y (and (in a y)
;;; (in y x))), prints as (exists y1 (and (in a y1) (in y1 y))).

(defun suffix-symbol-zq (suffix sym)

  (declare (type string suffix)
           (type symbol sym))
  (fix-intern-in-pkg-of-sym
   (concatenate 'string (symbol-name sym) suffix)
   sym))

(defun zq-display-guard (key val wrld)

; An entry name -> (formals kind bound tbody) is accepted only if zq-table,
; whose entries are checked against their events, has an entry for name with
; these formals and with the key of (kind bound formals tbody).  So a call of
; name prints as the formula that name means.

  (declare (xargs :mode :program))
  (case-match val
    ((formals kind bound tbody)
     (if (member-eq kind '(:zsub :zimg))
         (let ((entry (cdr (assoc-eq (suffix-symbol-zq "$PROP" key)
                                     (table-alist 'zfc-table wrld))))
               (tag (if (eq kind :zsub) 'zsub 'zimg)))
           (case-match entry
             ((!tag !key !formals !bound s u &)
              (mv-let (erp1 ts2)
                (acl2::translate-cmp s t nil t 'zq-display-guard wrld
                                     (acl2::default-state-vars nil))
                (mv-let (erp2 tu2)
                  (acl2::translate-cmp u t nil t 'zq-display-guard wrld
                                       (acl2::default-state-vars nil))
                  (and (not erp1) (not erp2)
                       (equal tbody (list ts2 tu2))))))
             (& nil)))
       (let ((pair (assoc-equal (zq-key kind bound formals tbody)
                                (table-alist 'zq-table wrld))))
         (and pair
              (eq (nth 0 (cdr pair)) key)
              (equal (nth 1 (cdr pair)) formals)))))
    (& nil)))

(table zq-display-table nil nil
       :guard (acl2::strict-table-guard (zq-display-guard key val world)))

(defun zq-fresh-var (v avoid n)
  (declare (xargs :mode :program))
  (let ((v2 (if (eql n 0) v (packn-pos (list v n) v))))
    (if (member-eq v2 avoid)
        (zq-fresh-var v avoid (1+ n))
      v2)))

(defun zq-display-vars (vars avoid)
  (declare (xargs :mode :program))
  (if (endp vars)
      nil
    (let ((v (acl2::genvar (car vars) (symbol-name (car vars)) 1 avoid)))
      (acons (car vars) v (zq-display-vars (cdr vars) (cons v avoid))))))

(defun zq-fresh-vars (vars avoid)

; Returns an alist mapping each of vars to a variable not in avoid, all
; distinct.

  (declare (xargs :mode :program))
  (if (endp vars)
      nil
    (let ((v (zq-fresh-var (car vars) avoid 0)))
      (acons (car vars) v (zq-fresh-vars (cdr vars) (cons v avoid))))))

(mutual-recursion
 (defun zq-display-term (term tbl avoid)

   (declare (xargs :mode :program))
   (cond
    ((or (acl2::variablep term) (acl2::fquotep term)) term)
    ((consp (car term)) ; lambda
     (cons (list 'lambda (cadr (car term))
                 (zq-display-term (caddr (car term)) tbl
                                  (union-eq (cadr (car term)) avoid)))
           (zq-display-term-lst (cdr term) tbl avoid)))
    (t
     (let ((entry (cdr (assoc-eq (car term) tbl))))
       (if (and entry
                (eql (len (car entry)) (len (cdr term))))
           (let* ((formals (nth 0 entry))
                  (kind (nth 1 entry))
                  (setp (member-eq kind '(:zsub :zimg)))
                  (bound (if setp
                             (list (nth 2 entry))
                           (nth 2 entry)))
                  (tbody (nth 3 entry))
                  (ren (zq-display-vars bound
                                        (union-eq
                                         (acl2::all-vars1-lst (cdr term) nil)
                                         avoid)))
                  (alist (append ren (pairlis$ formals (cdr term))))
                  (vars (strip-cdrs ren))
                  (avoid2 (union-eq vars avoid)))
             (if setp
                 (list (if (eq kind :zsub) 'zsub 'zimg)
                       (car vars)
                       (zq-display-term (acl2::sublis-var alist (car tbody))
                                        tbl avoid2)
                       (zq-display-term (acl2::sublis-var alist (cadr tbody))
                                        tbl avoid2))
               (list kind
                     (if (cdr vars) vars (car vars))
                     (zq-display-term (acl2::sublis-var alist tbody) tbl
                                      avoid2))))
         (cons (car term) (zq-display-term-lst (cdr term) tbl avoid)))))))
 (defun zq-display-term-lst (terms tbl avoid)
   (declare (xargs :mode :program))
   (if (endp terms)
       nil
     (cons (zq-display-term (car terms) tbl avoid)
           (zq-display-term-lst (cdr terms) tbl avoid)))))

;;; Quant mode.  (set-quant-mode t) turns on what the quantifier hints
;;; (skolemize, witness, have, quant-rewrite) need, and those hints work only
;;; in quant mode.  It changes the display too: each bound variable of a
;;; quantified call is named by its own name followed by a hash of the call
;;; (y.K3P), the same in every goal the call appears in, so that a witness
;;; hint can name the quantifier; and a call of a function defined by a
;;; quantifier, such as (subset x y), prints with that quantifier:
;;; (:quant (subset x y) (forall a.K3P (implies (in a.K3P x) (in a.K3P y)))).
;;; This display is installed as ACL2's untranslate (see zq-untranslate),
;;; not as its untranslate-preprocess, since a preprocess is applied again to
;;; every subterm of what it returns, and would expand the call in (:quant
;;; call ...) again.

(table quant-mode nil nil
       :guard (and (eq key :on) (booleanp val)))

(defmacro set-quant-mode (flag)

; Local to the book or encapsulate it occurs in, as set-default-hints is, so
; that a book including this one is not affected.  Set-quant-mode! exports
; it.

  `(local (table quant-mode :on ,flag)))

(defmacro set-quant-mode! (flag)
  `(table quant-mode :on ,flag))

(defun quant-mode-p (wrld)
  (declare (xargs :mode :program))
  (cdr (assoc-eq :on (table-alist 'quant-mode wrld))))

(defun quant-mode-off-error (hint ctx state)
  (declare (xargs :mode :program :stobjs state))
  (er soft ctx
      "The ~x0 hint works only in quant mode.  Turn it on with ~x1."
      hint '(set-quant-mode t)))

;;; The hash of a call: FNV-1a (32 bits) over a fixed encoding of the
;;; translated term, so the same in every session.  Its low 15 bits give three
;;; characters from an alphabet without I, O, 0 and 1.

(defun zq-fnv (h b)
  (declare (xargs :mode :program))
  (mod (* (logxor h b) 16777619) 4294967296))

(defun zq-fnv-chars (cs h)
  (declare (xargs :mode :program))
  (if (endp cs)
      h
    (zq-fnv-chars (cdr cs) (zq-fnv h (char-code (car cs))))))

(defun zq-fnv-string (str h)
  (declare (xargs :mode :program))
  (zq-fnv-chars (coerce str 'list) h))

(defun zq-hash-term (x h)
  (declare (xargs :mode :program))
  (cond ((consp x)
         (zq-hash-term (cdr x) (zq-hash-term (car x) (zq-fnv h 1))))
        ((symbolp x)
         (zq-fnv-string (symbol-name x)
                        (zq-fnv (zq-fnv-string (symbol-package-name x)
                                               (zq-fnv h 2))
                                58)))
        ((stringp x) (zq-fnv-string x (zq-fnv h 3)))
        ((characterp x) (zq-fnv (zq-fnv h 4) (char-code x)))
        (t (zq-fnv-chars (acl2::explode-atom x 10) (zq-fnv h 5)))))

(defconst *zq-hash-alphabet* "ABCDEFGHJKLMNPQRSTUVWXYZ23456789")

(defun zq-hash-suffix (call)
  (declare (xargs :mode :program))
  (let ((h (zq-hash-term call 2166136261)))
    (coerce (list (char *zq-hash-alphabet* (mod h 32))
                  (char *zq-hash-alphabet* (mod (floor h 32) 32))
                  (char *zq-hash-alphabet* (mod (floor h 1024) 32)))
            'string)))

(defun zq-quant-names-1 (bound sfx avoid)
  (declare (xargs :mode :program))
  (if (endp bound)
      nil
    (let* ((v (car bound))
           (cand (fix-intern-in-pkg-of-sym
                  (concatenate 'string (symbol-name v) "." sfx)
                  v))
           (name (if (member-eq cand avoid)
                     (acl2::genvar v (symbol-name cand) 1 avoid)
                   cand)))
      (acons v name (zq-quant-names-1 (cdr bound) sfx (cons name avoid))))))

(defun zq-quant-names (call bound avoid)

; An alist from the bound variables of call to their names in quant mode: each
; named by itself, a dot and the hash of call (renamed further only in the
; unlikely case that the name is a variable of the goal).

  (declare (xargs :mode :program))
  (zq-quant-names-1 bound (zq-hash-suffix call) avoid))

(defun zq-defined-quant (fn ztbl)

; For a function defined by a quantifier (in zq-table but not generated, so
; printed as a call), (formals kind bound tbody), with tbody the translated
; body; nil otherwise.

  (declare (xargs :mode :program))
  (cond ((endp ztbl) nil)
        ((eq (car (cdar ztbl)) fn)
         (let* ((key (caar ztbl))
                (val (cdar ztbl))
                (args (nth 1 val))
                (bvars (nth 3 val))
                (bound (if (symbolp bvars) (list bvars) bvars))
                (alist (append (pairlis$ (strip-cdrs
                                          (zq-canonical-vars 'zq-f 0 args))
                                         args)
                               (pairlis$ (strip-cdrs
                                          (zq-canonical-vars 'zq-b 0 bound))
                                         bound))))
           (list args (nth 0 key) bound (acl2::sublis-var alist (nth 3 key)))))
        (t (zq-defined-quant fn (cdr ztbl)))))

(mutual-recursion
 (defun zq-qdisplay-term (term tbl ztbl avoid acc)

; Quant mode's display of term: (mv new acc), where acc collects (call . names)
; for each quantified call, names its bound variables as displayed.

   (declare (xargs :mode :program))
   (cond
    ((or (acl2::variablep term) (acl2::fquotep term)) (mv term acc))
    ((consp (car term))
     (mv-let (body acc)
       (zq-qdisplay-term (caddr (car term)) tbl ztbl
                         (union-eq (cadr (car term)) avoid) acc)
       (mv-let (args acc)
         (zq-qdisplay-term-lst (cdr term) tbl ztbl avoid acc)
         (mv (cons (list 'lambda (cadr (car term)) body) args) acc))))
    (t
     (let* ((entry (cdr (assoc-eq (car term) tbl)))
            (entry (and entry
                        (eql (len (car entry)) (len (cdr term)))
                        entry))
            (dentry (and (not entry)
                         (zq-defined-quant (car term) ztbl)))
            (dentry (and dentry
                         (eql (len (car dentry)) (len (cdr term)))
                         dentry))
            (e (or entry dentry)))
       (if (and e (member-eq (nth 1 e) '(:zsub :zimg)))
           (let* ((formals (nth 0 e))
                  (kind (nth 1 e))
                  (tbody (nth 3 e))
                  (ren (zq-display-vars (list (nth 2 e))
                                        (union-eq
                                         (acl2::all-vars1-lst (cdr term) nil)
                                         avoid)))
                  (alist (append ren (pairlis$ formals (cdr term))))
                  (v (cdar ren))
                  (avoid2 (cons v avoid)))
             (mv-let (a acc)
               (zq-qdisplay-term (acl2::sublis-var alist (car tbody)) tbl ztbl
                                 avoid2 acc)
               (mv-let (b acc)
                 (zq-qdisplay-term (acl2::sublis-var alist (cadr tbody)) tbl
                                   ztbl avoid2 acc)
                 (mv (list (if (eq kind :zsub) 'zsub 'zimg) v a b) acc))))
         (if e
             (let* ((formals (nth 0 e))
                    (kind (nth 1 e))
                    (bound (nth 2 e))
                    (tbody (nth 3 e))
                    (ren (zq-quant-names term bound
                                         (union-eq
                                          (acl2::all-vars1-lst (cdr term) nil)
                                          avoid)))
                    (alist (append ren (pairlis$ formals (cdr term))))
                    (vars (strip-cdrs ren))
                    (avoid2 (union-eq vars avoid))
                    (acc (cons (cons term vars) acc)))
               (mv-let (body acc)
                 (zq-qdisplay-term (acl2::sublis-var alist tbody) tbl ztbl
                                   avoid2 acc)
                 (let ((q (list kind (if (cdr vars) vars (car vars)) body)))
                   (if entry
                       (mv q acc)
                     (mv-let (args acc)
                       (zq-qdisplay-term-lst (cdr term) tbl ztbl avoid acc)
                       (mv (list :quant (cons (car term) args) q)
                           acc))))))
           (mv-let (args acc)
             (zq-qdisplay-term-lst (cdr term) tbl ztbl avoid acc)
             (mv (cons (car term) args) acc))))))))
 (defun zq-qdisplay-term-lst (terms tbl ztbl avoid acc)
   (declare (xargs :mode :program))
   (if (endp terms)
       (mv nil acc)
     (mv-let (a acc)
       (zq-qdisplay-term (car terms) tbl ztbl avoid acc)
       (mv-let (r acc)
         (zq-qdisplay-term-lst (cdr terms) tbl ztbl avoid acc)
         (mv (cons a r) acc))))))

(defun zq-plain-display (term wrld)

; The display of term outside quant mode, or nil if it does not change.  It
; is also the form to use when a term is turned back into an event, since
; quant mode's display adds :quant to calls.

  (declare (xargs :mode :program))
  (let ((tbl (table-alist 'zq-display-table wrld)))
    (and tbl
         (let ((new (zq-display-term term tbl (acl2::all-vars term))))
           (and (not (equal new term))
                new)))))

(defun zq-untranslate-preprocess (term wrld)
  (declare (xargs :mode :program))
  (zq-plain-display term wrld))

(defun zq-display-node-p (x)
  (declare (xargs :mode :program))
  (and (consp x)
       (member-eq (car x) '(forall exists zsub zimg :quant))))

(mutual-recursion
 (defun zq-abstract-nodes (x n alist)

; X is a term in which quant mode's display has put display nodes ((forall v
; body), (:quant call q), ...).  Returns (mv x' n alist): x' with each
; outermost node replaced by a fresh variable, alist pairing the variables
; with the nodes.

   (declare (xargs :mode :program))
   (cond ((or (atom x) (eq (car x) 'quote)) (mv x n alist))
         ((zq-display-node-p x)
          (let ((v (acl2::packn-pos (list 'zq-display-node- n) 'zq-table)))
            (mv v (1+ n) (acons v x alist))))
         ((consp (car x))
          (mv-let (body n alist)
            (zq-abstract-nodes (caddr (car x)) n alist)
            (mv-let (args n alist)
              (zq-abstract-nodes-lst (cdr x) n alist)
              (mv (cons (list 'lambda (cadr (car x)) body) args) n alist))))
         (t (mv-let (args n alist)
              (zq-abstract-nodes-lst (cdr x) n alist)
              (mv (cons (car x) args) n alist)))))
 (defun zq-abstract-nodes-lst (xs n alist)
   (declare (xargs :mode :program))
   (if (endp xs)
       (mv nil n alist)
     (mv-let (a n alist)
       (zq-abstract-nodes (car xs) n alist)
       (mv-let (r n alist)
         (zq-abstract-nodes-lst (cdr xs) n alist)
         (mv (cons a r) n alist))))))

(defun zq-subst-tree (alist x)
  (declare (xargs :mode :program))
  (cond ((atom x)
         (let ((pair (and (symbolp x) (assoc-eq x alist))))
           (if pair (cdr pair) x)))
        (t (cons (zq-subst-tree alist (car x))
                 (zq-subst-tree alist (cdr x))))))

(mutual-recursion
 (defun zq-render (x iff-flg wrld)

; The untranslation of x, a term with display nodes: the nodes are taken out,
; the rest is untranslated as usual (without a preprocess), and the rendered
; nodes are put back.

   (declare (xargs :mode :program))
   (mv-let (y n alist)
     (zq-abstract-nodes x 0 nil)
     (declare (ignore n))
     (zq-subst-tree (zq-render-nodes alist wrld)
                    (acl2::untranslate1 y iff-flg (acl2::untrans-table wrld)
                                        nil wrld))))
 (defun zq-render-nodes (alist wrld)
   (declare (xargs :mode :program))
   (if (endp alist)
       nil
     (let ((node (cdar alist)))
       (acons (caar alist)
              (case (car node)
                (:quant (list :quant
                              (zq-render (nth 1 node) nil wrld)
                              (zq-render (nth 2 node) nil wrld)))
                ((zsub zimg) (list (nth 0 node) (nth 1 node)
                                   (zq-render (nth 2 node) nil wrld)
                                   (zq-render (nth 3 node) nil wrld)))
                (otherwise (list (nth 0 node) (nth 1 node)
                                 (zq-render (nth 2 node) t wrld))))
              (zq-render-nodes (cdr alist) wrld))))))

(defun zq-untranslate (term iff-flg wrld)

; ACL2's untranslate (see user-defined-functions-table): quant mode's display
; when quant mode is on, else the usual untranslate, with the preprocess
; above.

  (declare (xargs :mode :program))
  (if (quant-mode-p wrld)
      (mv-let (new acc)
        (zq-qdisplay-term term (table-alist 'zq-display-table wrld)
                          (table-alist 'zq-table wrld)
                          (acl2::all-vars term) nil)
        (declare (ignore acc))
        (zq-render new iff-flg wrld))
    (acl2::untranslate* term iff-flg wrld)))

(defun zq-untranslate-lst-1 (lst iff-flg wrld)
  (declare (xargs :mode :program))
  (if (endp lst)
      nil
    (cons (zq-untranslate (car lst) iff-flg wrld)
          (zq-untranslate-lst-1 (cdr lst) iff-flg wrld))))

(defun zq-untranslate-lst (lst iff-flg wrld)
  (declare (xargs :mode :program))
  (if (quant-mode-p wrld)
      (zq-untranslate-lst-1 lst iff-flg wrld)
    (acl2::untranslate*-lst lst iff-flg wrld)))

; WARNING: ACL2 has a single untranslate-preprocess entry.  Another book that
; sets it, for example misc/untranslate-patterns, overrides this one if it is
; included later, and is overridden by this one if it is included earlier.
; Then calls of zq$n print as calls, or the other book's patterns are not
; applied.  Nothing that is proved changes.

(table acl2::user-defined-functions-table
       'acl2::untranslate-preprocess
       'zq-untranslate-preprocess)

(table acl2::user-defined-functions-table
       'acl2::untranslate
       'zq-untranslate)

(table acl2::user-defined-functions-table
       'acl2::untranslate-lst
       'zq-untranslate-lst)

;;; The elaborator.  For a term x it returns (mv erp (list new ph pending
;;; events) state), where new is x with quantifiers replaced by calls, ph is x
;;; with quantifiers replaced by placeholders, pending is the alist of
;;; canonical keys to names created so far, and events are the events
;;; creating them, innermost first.

(defun zq-sk-options (opts)

  (declare (xargs :mode :program))
  (cond ((or (endp opts) (endp (cdr opts))) nil)
        ((member-eq (car opts) *zq-defun-sk-options*)
         (list* (car opts) (cadr opts) (zq-sk-options (cddr opts))))
        (t (zq-sk-options (cddr opts)))))

(defun zq-fwd-flatten (body)

; (mv hyps concl) for a forall body: the hypotheses of nested implies, and
; the conclusion.

  (declare (xargs :mode :program))
  (if (and (consp body) (eq (car body) 'implies)
           (consp (cdr body)) (consp (cddr body)))
      (mv-let (hyps concl)
        (zq-fwd-flatten (caddr body))
        (mv (cons (cadr body) hyps) concl))
    (mv nil body)))

(defun zq-fwd-event (name args kind body-new opts)

; The forward-chaining rule <thm>$forward of a forall: (implies (and (f xs)
; h1 ... hn) c) for the body (implies h1 (implies ... (implies hn c))).  If
; it is not a legal forward-chaining rule (a bound variable only in c, for
; example), it is stored with :rule-classes nil.

  (declare (xargs :mode :program))
  (let* ((thm (zq-thm-name name kind opts))
         (fwd (acl2::add-suffix thm "$FORWARD"))
         (call (cons name args)))
    (mv-let (hyps concl)
      (zq-fwd-flatten body-new)
      (let ((formula `(implies (and ,call ,@hyps) ,concl))
            (hints `(("Goal" :use ,thm
                      :in-theory (theory 'acl2::minimal-theory)))))
        `(make-event
          '(:or (defthm ,fwd ,formula :hints ,hints
                  :rule-classes ((:forward-chaining :trigger-terms (,call))))
                (defthm ,fwd ,formula :hints ,hints
                  :rule-classes nil)))))))

(defun zq-quant-events (name args kind bound body-new key dcls opts
                             verify-event tbody)

; Tbody is non-nil for a generated function, which is then entered in
; zq-display-table so that its calls print as quantifiers.

  (declare (xargs :mode :program))
  (let ((bvars (if (cdr bound) bound (car bound))))
    `((defun-sk ,name ,args
        ,@(zq-defun-sk-rest name kind bvars body-new dcls opts))

; As for the other definitions of defunz, the definition is disabled; so is
; the -necc/-suff theorem, which the witness hint uses.

      (in-theory (disable ,name ,(zq-thm-name name kind opts)))
      ,@(and (eq kind 'forall)
             (list (zq-fwd-event name args kind body-new opts)))
      ,@(and verify-event (list verify-event))
      (table zq-table ',key
             '(,name ,args ,kind ,bvars ,body-new ,dcls
                     ,(zq-sk-options opts)))
      ,@(and tbody
             `((table zq-display-table ',name
                      '(,args ,kind ,bound ,tbody)))))))

(defun zimg-y (x args)
  (declare (xargs :mode :program))
  (zq-fresh-var 'y (cons x args) 0))

(defun zimg-exists-name (name)
  (declare (xargs :mode :program))
  (packn (list name '$exists)))

(defun zimg-events (name args x a-new term-new ta tterm guard)
  (declare (xargs :mode :program))
  (let* ((y (zimg-y x args))
         (qargs (cons y args))
         (tbody `(if (in ,x ,ta) (equal ,y ,tterm) 'nil))
         (q (zimg-exists-name name)))
    (append (zq-quant-events q qargs 'exists (list x)
                             `(and (in ,x ,a-new) (equal ,y ,term-new))
                             (zq-key 'exists (list x) qargs tbody)
                             nil nil nil tbody)
            `((zimg-define ,name ,args ,x ,a-new ,term-new ,guard)))))

;;; Matching.  A quantifier or set-builder whose exact formula has no function
;;; becomes a call of a function whose formula it is an instance of: the
;;; function's arguments may be bound to terms, but its bound variables only to
;;; the formula's own bound variables, and the terms may not mention those.
;;; So (zimg y b (cons (car x) y)) becomes a call of the function for
;;; (zimg y b (cons x y)), with (car x) for x.  Among several matches the most
;;; specific one wins (the one whose terms are smallest), then the most recent.
;;;
;;; When nothing matches, a new function is made, in the most general form:
;;; the maximal subterms that do not mention the bound variables (other than
;;; variables and constants) become arguments, one for each occurrence.  The
;;; setting :new-function in zq-settings says whether that is announced with a
;;; warning (:warn, the default), refused (:error), or done quietly (:quiet).

(defun zq-gen-var (term alist avoid)

; Each occurrence gets its own variable, so that the new function is as
; general as possible; matching finds its instances, including those with
; equal terms in several places.

  (declare (xargs :mode :program))
  (let ((v (zq-fresh-var 'g (append (strip-cars alist) avoid) 0)))
    (mv v (acons v term alist))))

(defun zq-list-term (terms)
  (declare (xargs :mode :program))
  (if (endp terms)
      acl2::*nil*
    (list 'cons (car terms) (zq-list-term (cdr terms)))))

(mutual-recursion
 (defun zq-gen (x bound avoid alist)
   (declare (xargs :mode :program))
   (cond ((or (acl2::variablep x) (acl2::fquotep x)) (mv x alist))
         ((not (intersectp-eq bound (acl2::all-vars x)))
          (zq-gen-var x alist avoid))
         ((and (eq (car x) 'zq-placeholder)
               (acl2::quotep (cadr x)))
          (mv-let (elts alist)
            (zq-gen-lst (translated-list-elements (caddr x)) bound avoid
                        alist)
            (mv (list 'zq-placeholder (cadr x) (zq-list-term elts)) alist)))
         (t (mv-let (args alist)
              (zq-gen-lst (cdr x) bound avoid alist)
              (mv (cons (car x) args) alist)))))
 (defun zq-gen-lst (x bound avoid alist)
   (declare (xargs :mode :program))
   (if (endp x)
       (mv nil alist)
     (mv-let (a alist)
       (zq-gen (car x) bound avoid alist)
       (mv-let (rest alist)
         (zq-gen-lst (cdr x) bound avoid alist)
         (mv (cons a rest) alist))))))

(defun sublis-var-to-terms (vars alist)
  (declare (xargs :mode :program))
  (if (endp vars)
      nil
    (cons (let ((pair (assoc-eq (car vars) alist)))
            (if pair (cdr pair) (car vars)))
          (sublis-var-to-terms (cdr vars) alist))))

(defun zq-gen-parts (terms-ph bound)

; Returns nil if no subterm of terms-ph is generalized, else (gterms gargs
; actuals-ph actuals): the general terms (with calls), their arguments, and
; the terms to call the function on, with placeholders and with calls.

  (declare (xargs :mode :program))
  (mv-let (gterms-ph alist)
    (zq-gen-lst terms-ph bound
                (append bound (acl2::all-vars1-lst terms-ph nil)) nil)
    (and alist
         (let* ((gterms (placeholders-to-calls-lst gterms-ph))
                (gargs (set-difference-eq (term-list-vars-in-order gterms nil)
                                          bound))
                (actuals-ph (sublis-var-to-terms gargs alist)))
           (list gterms gargs actuals-ph
                 (placeholders-to-calls-lst actuals-ph))))))

;;; Matching (see above)

(table zq-settings :new-function :warn)

; With (table zq-settings :verbose t), defunz, defthmz and the other macros
; print all their output; otherwise only what matters (see zq-quiet in
; base.lisp).

(table zq-settings :verbose nil)

(defun zq-verbose-p (wrld)
  (declare (xargs :mode :program))
  (cdr (assoc-eq :verbose (table-alist 'zq-settings wrld))))

(defun zq-new-function-setting (wrld)
  (declare (xargs :mode :program))
  (let ((pair (assoc-eq :new-function (table-alist 'zq-settings wrld))))
    (if pair (cdr pair) :warn)))

(defun zq-fvars (n)
  (declare (xargs :mode :program))
  (strip-cdrs (zq-canonical-vars 'zq-f 0 (make-list n))))

(defun zq-bound-ok (bvars alist)

; Each of bvars, if bound by the match, is bound to itself.

  (declare (xargs :mode :program))
  (or (endp bvars)
      (and (let ((pair (assoc-eq (car bvars) alist)))
             (or (null pair) (eq (cdr pair) (car bvars))))
           (zq-bound-ok (cdr bvars) alist))))

(defun zq-match-actuals (fvars alist bvars)

; The terms bound to fvars, or :fail if one is unbound or mentions bvars.

  (declare (xargs :mode :program))
  (if (endp fvars)
      nil
    (let ((pair (assoc-eq (car fvars) alist)))
      (if (or (null pair)
              (intersectp-eq bvars (acl2::all-vars (cdr pair))))
          :fail
        (let ((rest (zq-match-actuals (cdr fvars) alist bvars)))
          (if (eq rest :fail)
              :fail
            (cons (cdr pair) rest)))))))

(defun zq-match-terms (pats terms nargs bvars)

; The actuals for a function whose key has formula pats, to give terms (with
; bound variables already renamed bvars), or :fail.

  (declare (xargs :mode :program))
  (mv-let (ans alist)
    (acl2::one-way-unify (cons 'zq-match pats) (cons 'zq-match terms))
    (if (and ans (zq-bound-ok bvars alist))
        (zq-match-actuals (zq-fvars nargs) alist bvars)
      :fail)))

(defun zq-key-shape (key)

; (header nargs pats) for a key in zq-table or zfc-table: the header is
; (kind nbound) for a quantifier, (tag) for a set-builder.

  (declare (xargs :mode :program))
  (if (member-eq (car key) '(:zsub :zimg))
      (list (list (car key)) (nth 1 key) (nthcdr 2 key))
    (list (list (car key) (nth 1 key)) (nth 2 key) (nthcdr 3 key))))

(defun zq-actuals-size (actuals)
  (declare (xargs :mode :program))
  (if (endp actuals)
      0
    (+ (acl2-count (car actuals)) (zq-actuals-size (cdr actuals)))))

(defun zq-better-match (size rank best)

; Best is nil or (name actuals size rank).

  (declare (xargs :mode :program))
  (or (null best)
      (< size (nth 2 best))
      (and (eql size (nth 2 best))
           (> rank (nth 3 best)))))

(defun zq-match-cands (cands header terms bvars best)

; Cands is a list of (key name . rank).

  (declare (xargs :mode :program))
  (if (endp cands)
      best
    (let* ((key (car (car cands)))
           (name (cadr (car cands)))
           (rank (cddr (car cands)))
           (shape (and (consp key) (zq-key-shape key)))
           (actuals (if (and shape
                             (equal (nth 0 shape) header)
                             (natp (nth 1 shape))
                             (eql (len (nth 2 shape)) (len terms)))
                        (zq-match-terms (nth 2 shape) terms (nth 1 shape)
                                        bvars)
                      :fail))
           (size (and (not (eq actuals :fail)) (zq-actuals-size actuals))))
      (zq-match-cands (cdr cands) header terms bvars
                      (if (and size (zq-better-match size rank best))
                          (list name actuals size rank)
                        best)))))

(defun zq-rank (name wrld)
  (declare (xargs :mode :program))
  (or (getpropc name 'acl2::absolute-event-number nil wrld) 0))

(defun zq-pending-cands (pending)

; Functions of the current elaboration, not yet defined: the most recent.

  (declare (xargs :mode :program))
  (if (endp pending)
      nil
    (cons (list* (caar pending) (cdar pending) (expt 2 60))
          (zq-pending-cands (cdr pending)))))

(defun zq-table-cands (alist verify wrld)
  (declare (xargs :mode :program))
  (cond ((endp alist) nil)
        ((and (consp (car alist))
              (consp (cdar alist))
              (symbolp (car (cdar alist)))
              (or (not verify)
                  (equal (getpropc (car (cdar alist)) 'acl2::guard acl2::*t*
                                   wrld)
                         acl2::*t*)))
         (cons (list* (caar alist) (car (cdar alist))
                      (zq-rank (car (cdar alist)) wrld))
               (zq-table-cands (cdr alist) verify wrld)))
        (t (zq-table-cands (cdr alist) verify wrld))))

(defun zs-table-cands (alist wrld)
  (declare (xargs :mode :program))
  (cond ((endp alist) nil)
        ((and (consp (car alist))
              (consp (cdar alist))
              (member-eq (car (cdar alist)) '(zsub zimg)))
         (let ((key (zs-entry-key (cdar alist) wrld)))
           (if key
               (cons (list* key (nth 1 (cdar alist))
                            (zq-rank (nth 1 (cdar alist)) wrld))
                     (zs-table-cands (cdr alist) wrld))
             (zs-table-cands (cdr alist) wrld))))
        (t (zs-table-cands (cdr alist) wrld))))

(defun zq-match-quant (kind bound tbody pending verify wrld)

; Nil, or (name actuals) for a quantifier with translated body tbody.

  (declare (xargs :mode :program))
  (let* ((balist (zq-canonical-vars 'zq-b 0 bound))
         (best (zq-match-cands
                (append (zq-pending-cands pending)
                        (zq-table-cands (table-alist 'zq-table wrld) verify
                                        wrld))
                (list kind (len bound))
                (list (acl2::sublis-var balist tbody))
                (strip-cdrs balist) nil)))
    (and best (list (nth 0 best) (nth 1 best)))))

(defun zq-match-set (tag xv ts tu pending wrld)
  (declare (xargs :mode :program))
  (let* ((balist (list (cons xv 'zq-b0)))
         (best (zq-match-cands
                (append (zq-pending-cands pending)
                        (zs-table-cands (table-alist 'zfc-table wrld) wrld))
                (list tag)
                (list (acl2::sublis-var balist ts)
                      (acl2::sublis-var balist tu))
                '(zq-b0) nil)))
    (and best (list (nth 0 best) (nth 1 best)))))

(mutual-recursion
 (defun zq-calls-to-placeholders (term names)

; Calls of names (functions of the current elaboration, not yet defined)
; become placeholders, so that the term translates.

   (declare (xargs :mode :program))
   (cond ((or (acl2::variablep term) (acl2::fquotep term)) term)
         ((consp (car term))
          (cons (car term) (zq-calls-to-placeholders-lst (cdr term) names)))
         ((member-eq (car term) names)
          (list 'zq-placeholder (list 'quote (car term))
                (zq-list-term (zq-calls-to-placeholders-lst (cdr term)
                                                            names))))
         (t (cons (car term) (zq-calls-to-placeholders-lst (cdr term)
                                                           names)))))
 (defun zq-calls-to-placeholders-lst (terms names)
   (declare (xargs :mode :program))
   (if (endp terms)
       nil
     (cons (zq-calls-to-placeholders (car terms) names)
           (zq-calls-to-placeholders-lst (cdr terms) names)))))

(defun zq-new-function-check (name formula ctx wrld state)
  (declare (xargs :mode :program :stobjs state))
  (case (zq-new-function-setting wrld)
    (:error (er soft ctx
                "No function matches ~x0.  Define one with defunz first, or ~
                 allow new functions with (table zq-settings :new-function ~
                 :warn)."
                formula))
    (:quiet (value nil))
    (t (pprogn (acl2::warning$ ctx "Zq"
                               "No function matches ~x0, so ~x1 is generated ~
                                for it."
                               formula name)
               (value nil)))))

(mutual-recursion
 (defun elab-q (x pending verify ctx wrld state)
   (declare (xargs :mode :program :stobjs state))
   (cond
    ((or (atom x) (eq (car x) 'quote))
     (value (list x x pending nil)))
    ((quant-form-p x)
     (let ((kind (car x))
           (bound (quant-bound-vars x)))
       (er-let* ((r (elab-q (caddr x) pending verify ctx wrld state)))
         (let ((body-new (nth 0 r))
               (body-ph (nth 1 r))
               (pending (nth 2 r))
               (events (nth 3 r)))
           (er-let* ((tbody-ph (acl2::translate body-ph t nil t ctx wrld
                                                state)))
             (let* ((tbody (placeholders-to-calls tbody-ph))
                    (args (set-difference-eq (term-vars-in-order tbody nil)
                                             bound))
                    (key (zq-key kind bound args tbody))
                    (old (zq-lookup key pending verify wrld))
                    (m (and (not old)
                            (zq-match-quant kind bound tbody pending verify
                                            wrld)))
                    (old (if m (car m) old))
                    (g (and (not old) (zq-gen-parts (list tbody-ph) bound)))
                    (tbody (if g (car (nth 0 g)) tbody))
                    (body-new (if g tbody body-new))
                    (args (if g (nth 1 g) args))
                    (key (if g (zq-key kind bound args tbody) key))
                    (actuals (cond (m (cadr m)) (g (nth 3 g)) (t args)))
                    (actuals-ph (cond (m (zq-calls-to-placeholders-lst
                                          (cadr m) (strip-cdrs pending)))
                                      (g (nth 2 g))
                                      (t args)))
                    (name (or old
                              (zq-fresh-name (zq-name-prefix ctx :q) 1
                                             (strip-cdrs pending)
                                             wrld))))
              (er-progn
               (if old
                   (value nil)
                 (zq-new-function-check name x ctx wrld state))
               (value
                (list (cons name actuals)
                      `(zq-placeholder ',name (list ,@actuals-ph))
                      (if old pending (acons key name pending))
                      (cond
                       ((not old)
                        (append events
                                (zq-quant-events
                                 name args kind bound body-new key nil nil
                                 (and verify `(verify-guards ,name))
                                 tbody)))
                       ((and verify
                             (not (rassoc-eq old pending))
                             (not (eq (acl2::symbol-class old wrld)
                                      :common-lisp-compliant)))
                        (append events `((verify-guards ,old))))
                       (t events)))))))))))
    ((or (zsub-form-p x) (zimg-form-p x))
     (er-let* ((p (elab-zsub-parts x pending verify ctx wrld state)))
       (let* ((tag (if (eq (car x) 'zsub) :zsub :zimg))
              (xv (cadr x))
              (s-new (nth 0 p))
              (u-new (nth 1 p))
              (ts (nth 2 p))
              (tu (nth 3 p))
              (pending (nth 4 p))
              (events (nth 5 p))
              (args (set-difference-eq
                     (term-list-vars-in-order (list ts tu) nil)
                     (list xv)))
              (key (zs-key tag args xv ts tu))
              (old (zs-alias (zs-lookup key pending wrld) wrld))
              (m (and (not old) (zq-match-set tag xv ts tu pending wrld)))
              (old (if m (zs-alias (car m) wrld) old))
              (g (and (not old)
                      (zq-gen-parts (list (nth 6 p) (nth 7 p)) (list xv))))
              (ts (if g (car (nth 0 g)) ts))
              (tu (if g (cadr (nth 0 g)) tu))
              (s-new (if g ts s-new))
              (u-new (if g tu u-new))
              (args (if g (nth 1 g) args))
              (key (if g (zs-key tag args xv ts tu) key))
              (actuals (cond (m (cadr m)) (g (nth 3 g)) (t args)))
              (actuals-ph (cond (m (zq-calls-to-placeholders-lst
                                    (cadr m) (strip-cdrs pending)))
                                (g (nth 2 g))
                                (t args)))
              (name (or old
                        (zq-fresh-name (zq-name-prefix ctx (if (eq tag :zsub) :s :i))
                                       1
                                       (strip-cdrs pending) wrld))))
        (er-progn
         (if old
             (value nil)
           (zq-new-function-check name x ctx wrld state))
         (value
          (list (cons name actuals)
                `(zq-placeholder ',name (list ,@actuals-ph))
                (if old pending (acons key name pending))
                (cond
                 (old events)
                 ((eq tag :zsub)
                  (append events
                          `((zsub-define ,name ,args ,xv ,s-new ,u-new nil)
                            (table zq-display-table ',name
                                   '(,args :zsub ,xv (,ts ,tu))))))
                 (t
                  (append events
                          (zimg-events name args xv s-new u-new ts tu nil)
                          `((table zq-display-table ',name
                                   '(,args :zimg ,xv (,ts ,tu)))))))))))))
    (t (elab-q-lst x pending verify ctx wrld state))))
 (defun elab-zsub-parts (x pending verify ctx wrld state)

; Returns (s-new u-new ts tu pending events ts-ph tu-ph).

   (declare (xargs :mode :program :stobjs state))
   (let ((xv (cadr x)))
     (er-let* ((r1 (elab-q (caddr x) pending verify ctx wrld state))
               (r2 (elab-q (cadddr x) (nth 2 r1) verify ctx wrld state))
               (ts-ph (acl2::translate (nth 1 r1) t nil t ctx wrld state))
               (tphi-ph (acl2::translate (nth 1 r2) t nil t ctx wrld state)))
       (let ((ts (placeholders-to-calls ts-ph))
             (tphi (placeholders-to-calls tphi-ph)))
         (if (member-eq xv (acl2::all-vars ts))
             (er soft ctx
                 "The variable ~x0 of ~x1 occurs free in its set ~x2."
                 xv x (caddr x))
           (value (list (nth 0 r1) (nth 0 r2) ts tphi (nth 2 r2)
                        (append (nth 3 r1) (nth 3 r2))
                        ts-ph tphi-ph)))))))
 (defun elab-q-lst (x pending verify ctx wrld state)
   (declare (xargs :mode :program :stobjs state))
   (cond
    ((atom x) (value (list x x pending nil)))
    (t (er-let* ((r1 (elab-q (car x) pending verify ctx wrld state))
                 (r2 (elab-q-lst (cdr x) (nth 2 r1) verify ctx wrld
                                 state)))
         (value (list (cons (nth 0 r1) (nth 0 r2))
                      (cons (nth 1 r1) (nth 1 r2))
                      (nth 2 r2)
                      (append (nth 3 r1) (nth 3 r2)))))))))

(defun elab-quantifiers (term verify ctx state)

; Returns (mv erp (cons new-term events) state).

  (declare (xargs :mode :program :stobjs state))
  (er-let* ((r (elab-q term nil verify ctx (w state) state)))
    (value (cons (nth 0 r) (nth 3 r)))))

(mutual-recursion
 (defun zq-calls-p (x names)
   (declare (xargs :mode :program))
   (cond ((or (atom x) (eq (car x) 'quote)) nil)
         ((member-eq (car x) names) t)
         (t (zq-calls-p-lst x names))))
 (defun zq-calls-p-lst (x names)
   (declare (xargs :mode :program))
   (and (consp x)
        (or (zq-calls-p (car x) names)
            (zq-calls-p-lst (cdr x) names)))))

(mutual-recursion
 (defun zq-binder-calls-p (x names)

   (declare (xargs :mode :program))
   (cond ((or (atom x) (eq (car x) 'quote)) nil)
         ((or (quant-form-p x) (zsub-form-p x) (zimg-form-p x))
          (zq-calls-p (cddr x) names))
         (t (zq-binder-calls-p-lst x names))))
 (defun zq-binder-calls-p-lst (x names)
   (declare (xargs :mode :program))
   (and (consp x)
        (or (zq-binder-calls-p (car x) names)
            (zq-binder-calls-p-lst (cdr x) names)))))

(mutual-recursion
 (defun zq-has-quantifier (x)
   (declare (xargs :mode :program))
   (cond ((or (atom x) (eq (car x) 'quote)) nil)
         ((quant-form-p x) t)
         ((zsub-form-p x) t)
         ((zimg-form-p x) t)
         (t (zq-has-quantifier-lst x))))
 (defun zq-has-quantifier-lst (x)
   (declare (xargs :mode :program))
   (and (consp x)
        (or (zq-has-quantifier (car x))
            (zq-has-quantifier-lst (cdr x))))))

;;; The :witness hint

(defun zq-quant-info-1 (fn alist)
  (declare (xargs :mode :program))
  (cond ((endp alist) nil)
        ((and (consp (car alist))
              (consp (cdar alist))
              (eq (car (cdar alist)) fn))
         (let* ((val (cdar alist))
                (args (nth 1 val))
                (kind (nth 2 val))
                (bvars (nth 3 val))
                (opts (nth 6 val))
                (bound (if (symbolp bvars) (list bvars) bvars))
                (thm (or (zq-option :thm-name opts)
                         (acl2::add-suffix fn (if (eq kind 'exists)
                                                  "-SUFF"
                                                "-NECC")))))
           (list args kind bound thm)))
        (t (zq-quant-info-1 fn (cdr alist)))))

(mutual-recursion
 (defun zq-quant-calls (x alist acc)

; Adds to acc each call in term x of a quantified function, as (call . info).
; Lambda bodies are skipped, since their variables are not the clause's.

   (declare (xargs :mode :program))
   (cond ((or (atom x) (eq (car x) 'quote)) acc)
         (t (let* ((acc (zq-quant-calls-lst (cdr x) alist acc))
                   (info (and (symbolp (car x))
                              (zq-quant-info-1 (car x) alist))))
              (if (and info (not (assoc-equal x acc)))
                  (cons (cons x info) acc)
                acc)))))
 (defun zq-quant-calls-lst (x alist acc)
   (declare (xargs :mode :program))
   (if (endp x)
       acc
     (zq-quant-calls-lst (cdr x) alist
                         (zq-quant-calls (car x) alist acc)))))

(defun zq-eligible-calls-1 (clause alist acc)
  (declare (xargs :mode :program))
  (if (endp clause)
      acc
    (let* ((lit (car clause))
           (neg (and (consp lit) (eq (car lit) 'not)))
           (call (if neg (cadr lit) lit))
           (info (and (consp call)
                      (symbolp (car call))
                      (zq-quant-info-1 (car call) alist)))
           (acc (if info
                    (if (and (eq (nth 1 info) (if neg 'forall 'exists))
                             (not (assoc-equal call acc)))
                        (cons (cons call info) acc)
                      acc)
                  (zq-quant-calls call alist acc)))
           (acc (if (and info (consp call))
                    (zq-quant-calls-lst (cdr call) alist acc)
                  acc)))
      (zq-eligible-calls-1 (cdr clause) alist acc))))

(defun zq-eligible-calls (clause wrld)

; The calls in clause of quantified functions that a witness instantiates,
; as a list of (call . info).  A call that is a whole literal is taken only
; when an instance can help: an exists in the conclusion (a positive
; literal) or a forall in a hypothesis (a negated literal).  A call inside a
; literal, for example under equal, is always taken: its instance is true
; either way, and the case split on it can use it.

  (declare (xargs :mode :program))
  (reverse (zq-eligible-calls-1 clause (table-alist 'zq-table wrld) nil)))

(defun zq-instances-for-call (call info tuples used)
  (declare (xargs :mode :program))
  (cond ((endp tuples) nil)
        (t (let* ((args (nth 0 info))
                  (bound (nth 2 info))
                  (thm (nth 3 info))
                  (tuple (car tuples))
                  (inst (and (eql (len tuple) (len bound))
                             `(:instance ,thm
                                         ,@(pairlis$ args
                                                     (pairlis$ (cdr call)
                                                               nil))
                                         ,@(pairlis$ bound
                                                     (pairlis$ tuple nil)))))
                  (rest (zq-instances-for-call call info (cdr tuples) used)))
             (if (and inst (not (member-equal inst used)))
                 (cons inst rest)
               rest)))))

(defun zq-witness-instances (eligible tuples used)
  (declare (xargs :mode :program))
  (if (endp eligible)
      nil
    (union-equal (zq-instances-for-call (caar eligible) (cdar eligible)
                                        tuples used)
                 (zq-witness-instances (cdr eligible) tuples used))))

(defun zq-translate-terms (terms ctx wrld state)
  (declare (xargs :mode :program :stobjs state))
  (if (endp terms)
      (value nil)
    (er-let* ((tt (acl2::translate (car terms) t t t ctx wrld state))
              (rest (zq-translate-terms (cdr terms) ctx wrld state)))
      (value (cons tt rest)))))

(defun zq-elab-witness (w ctx wrld state)

; A witness is a term, or (:tuple term ... term).  Set-builders and
; quantifiers in it must already have their functions.

  (declare (xargs :mode :program :stobjs state))
  (let ((terms (if (and (consp w) (eq (car w) :tuple)) (cdr w) (list w))))
    (er-let* ((r (elab-q-lst terms nil nil ctx wrld state)))
      (if (nth 3 r)
          (er soft ctx
              "The witness ~x0 has a quantifier or set-builder that has no ~
               function yet.  Introduce it with defunz or a theorem first."
              w)
        (zq-translate-terms (nth 0 r) ctx wrld state)))))

(defun zq-elab-witnesses (ws ctx wrld state)
  (declare (xargs :mode :program :stobjs state))
  (if (endp ws)
      (value nil)
    (er-let* ((tuple (zq-elab-witness (car ws) ctx wrld state))
              (rest (zq-elab-witnesses (cdr ws) ctx wrld state)))
      (value (cons tuple rest)))))

(defun zq-tuples-in-vars (tuples vars)

; The tuples whose variables are all among vars.

  (declare (xargs :mode :program))
  (cond ((endp tuples) nil)
        ((subsetp-eq (acl2::all-vars1-lst (car tuples) nil) vars)
         (cons (car tuples) (zq-tuples-in-vars (cdr tuples) vars)))
        (t (zq-tuples-in-vars (cdr tuples) vars))))

(defun zq-witness-all-computed (ws used clause stable world ctx state)

; Instantiates every eligible call at each witness in ws, once the goal is
; stable.  A tuple with a variable that is not in the goal is not used yet: an
; instance at a variable the goal does not mention cannot help, and the
; variable may be one that a later hint introduces, such as the sk0, sk1, ...
; of skolemize.  For proofs that tools generate (see zq-witness-all); in a
; proof written by hand, use witness.

  (declare (xargs :mode :program :stobjs state))
  (if (not stable)
      (value nil)
    (er-let* ((tuples (zq-elab-witnesses ws ctx world state)))
      (let ((insts (zq-witness-instances
                    (zq-eligible-calls clause world)
                    (zq-tuples-in-vars tuples
                                       (acl2::all-vars1-lst clause nil))
                    used)))
        (value
         (and insts
              `(:computed-hint-replacement
                ((zq-witness-all-computed ',ws ',(append insts used) clause
                                          stable-under-simplificationp world
                                          ctx state))
                :use ,insts)))))))

(defmacro zq-witness-all (&rest ws)

; (zq-witness-all w ... w): the witness hint of generated proofs, which do not
; know the names of the quantifiers in their goals.  Each w is a term, or
; (:tuple term ... term).  It works whether quant mode is on or not.

  `(zq-witness-all-computed ',ws nil clause stable-under-simplificationp world
                            ctx state))

(defun zq-clause-quant-names (clause tbl ztbl acc)

; (call . names) for the quantified calls of clause, names as quant mode
; displays them.  A goal is printed one literal at a time.

  (declare (xargs :mode :program))
  (if (endp clause)
      acc
    (mv-let (new acc)
      (zq-qdisplay-term (car clause) tbl ztbl (acl2::all-vars (car clause))
                        acc)
      (declare (ignore new))
      (zq-clause-quant-names (cdr clause) tbl ztbl acc))))

(defun zq-calls-with-name (name names-alist acc)

; The calls in names-alist with a bound variable displayed as name.

  (declare (xargs :mode :program))
  (cond ((endp names-alist) acc)
        ((and (member-equal (symbol-name name)
                            (acl2::symbol-name-lst (cdar names-alist)))
              (not (member-equal (caar names-alist) acc)))
         (zq-calls-with-name name (cdr names-alist)
                             (cons (caar names-alist) acc)))
        (t (zq-calls-with-name name (cdr names-alist) acc))))

(defun zq-witnesses-fit (ws n)

; Whether each witness in ws fits a quantifier with n bound variables: a
; (:tuple term ... term) of n terms when n > 1, else a term.

  (declare (xargs :mode :program))
  (or (endp ws)
      (and (let ((w (car ws)))
             (if (> n 1)
                 (and (consp w)
                      (eq (car w) :tuple)
                      (true-listp w)
                      (eql (len (cdr w)) n))
               (not (and (consp w) (eq (car w) :tuple)))))
           (zq-witnesses-fit (cdr ws) n))))

(defun zq-witness-terms-list (terms wrld)

; The witnesses of (witness name terms): terms itself when it is a list of
; witnesses, else the one witness it is.  A list whose first element is
; :tuple, a function or a macro (or quote or lambda) is one witness.

  (declare (xargs :mode :program))
  (cond ((atom terms) (list terms))
        ((eq (car terms) :tuple) (list terms))
        ((and (symbolp (car terms))
              (or (member-eq (car terms) '(quote lambda))
                  (acl2::function-symbolp (car terms) wrld)
                  (getpropc (car terms) 'acl2::macro-args nil wrld)))
         (list terms))
        (t terms)))

(defun zq-witness-computed (name terms used clause world ctx state)

; The witness hint: instantiates the quantified call of the goal one of whose
; bound variables quant mode displays as name, at each of terms.  The
; instances are added as soon as that call and the variables of a term are in
; the goal, not once the goal is stable, so that the simplification that
; follows uses them.

  (declare (xargs :mode :program :stobjs state))
  (if (not (quant-mode-p world))
      (quant-mode-off-error 'witness ctx state)
    (let* ((terms (zq-witness-terms-list terms world))
           (names-alist (zq-clause-quant-names
                         clause (table-alist 'zq-display-table world)
                         (table-alist 'zq-table world) nil))
           (calls (zq-calls-with-name name names-alist nil)))
      (cond
       ((endp calls) (value nil))
       ((cdr calls)
        (er soft ctx
            "The name ~x0 in a witness hint names more than one quantified ~
             call of the goal: ~&1."
            name calls))
       (t
        (let* ((call (car calls))
               (info (zq-quant-info-1 (car call) (table-alist 'zq-table world)))
               (eligible (and info
                              (assoc-equal call (zq-eligible-calls clause
                                                                   world)))))
          (if (not eligible)
              (value nil)
            (er-let* ((tuples
                       (cond
                        ((zq-witnesses-fit terms (len (nth 2 info)))
                         (zq-elab-witnesses terms ctx world state))
                        ((cdr (nth 2 info))
                         (er soft ctx
                             "The quantifier named ~x0 has ~x1 bound ~
                              variables, so each witness for it must be ~
                              (:tuple term ... term) with ~x1 terms, but the ~
                              witnesses are ~x2."
                             name (len (nth 2 info)) terms))
                        (t
                         (er soft ctx
                             "The quantifier named ~x0 has one bound ~
                              variable, so each witness for it must be a ~
                              term, not a :tuple, but the witnesses are ~x1."
                             name terms)))))
              (let ((insts (zq-instances-for-call
                            call info
                            (zq-tuples-in-vars tuples
                                               (acl2::all-vars1-lst clause nil))
                            used)))
                (value
                 (and insts
                      `(:computed-hint-replacement
                        ((zq-witness-computed ',name ',terms
                                              ',(append insts used)
                                              clause world ctx state))
                        :use ,insts))))))))))))

(defmacro witness (name terms)

; (witness name (w ... w)), in a list of hints, instantiates the quantified
; call of the goal one of whose bound variables is displayed as name (in
; quant mode, a variable with the hash of its call, such as y.K3P) at each w.
; For a quantifier with one bound variable each w is a term; with several,
; each w is (:tuple term ... term), one term for each bound variable in the
; order displayed.  The list may be given as its one witness: (witness name
; term) or (witness name (:tuple term ... term)).  It needs quant mode.

  (cond ((not (and (symbolp name) name (not (keywordp name))))
         (er hard 'witness
             "The first argument of a witness hint must be the name of a ~
              bound variable as quant mode displays it, but it is ~x0."
             name))
        ((and (consp terms) (not (true-listp terms)))
         (er hard 'witness
             "The second argument of a witness hint must be a term or a ~
              list of terms, but it is ~x0."
             terms))
        (t `(zq-witness-computed ',name ',terms nil clause world ctx
                                 state))))

