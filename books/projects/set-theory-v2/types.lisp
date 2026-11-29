; License: A 3-clause BSD license.  See the LICENSE file distributed with ACL2.

(in-package "ZF")

; Experiment: types for ACL2(zfc), following ACL2s (defdata, register-type,
; defdata-subtype, definec) in syntax and in what is generated, adapted to
; sets.
;
; TYPES.  As in defdata, a type has a name, say nat, and a predicate, natp.
; A type may have parameters (not in defdata): (subset-of a) has predicate
; (subset-ofp x a).  A type is a class {x : (namep x . params)} unless it is
; proved to be a set.
;
;   (deftypez name texp [:satisfies phi] [:is-set t] [:hyps hs] [:hints h]
;     [:props ps])
;   (deftypez (name p1 ... pk) texp ...)
;
; As defdata's, a predicate without quantifiers has guard t, and its guards
; are verified when they can be (so that it can be used in guards, as definez
; does).
;
; defines the predicate (namep x p1 ... pk) from the type expression texp
; (the variable is x, as in defdata), with defunz, so the predicate may have
; quantifiers.  Type expressions (compare defdata's):
;
;   'c, numbers, strings, t, nil     the constant
;   T, (T a1 ... ak)                 a registered type; the ai are terms over
;                                    the parameters
;   (oneof e1 ... en), (or ...), (anyof ...)
;   (cons e1 e2)                     conses
;   (enum L), (member L)             members of the list L
;   (listof e)                       true lists of e (at the top only; the
;                                    predicate is then recursive)
;   name, (name p1 ... pk)           the type being defined (recursion)
;   (elementof S)                    elements of the set S (ZF)
;   (subsetof e)                     sets of elements of e (ZF)
;
; and :satisfies phi (as in defdata) conjoins phi, a term over x and the
; parameters.
;
; :IS-SET T.  The type is a set.  Then
;
;   name$is-set (params):  (exists s (forall x (equal (in x s) (namep x ...))))
;
; is defined (a defun-sk, by defunz) with Skolem witness name$type, and the
; proof obligation
;
;   name$is-set-holds:  hs => (name$is-set . params)
;
; is proved, with :hints, or, for a type built from types that are sets, with
; hints generated from the set that the expression denotes (union2 for
; oneof, cartesian for cons, powerset for subsetof, Comprehension for
; :satisfies): first name$witness-in, the membership rule of that set, then
; the obligation by (witness set).  Then name$type is the set of the type:
;
;   name$type-in:  hs => (equal (in x (name$type . params)) (namep x . params))
;
; The props of the sets used in the proof (the terms of its witness hints)
; are added (see with-props-of); :props adds more.
;
; (register-typez name :predicate p [:params (p1 ...)] [:is-set t] ...)
; registers an existing predicate, as register-type does (natp, booleanp).
;
; (defdata-subtypez T1 T2) and (defdata-disjointz T1 T2) prove
; T1-is-subtype-of-T2 and T1-is-disjoint-with-T2, as defdata-subtype and
; defdata-disjoint do.
;
; TYPED DEFINITIONS, as definec:
;
;   (definez f (x1 :T1 x2 :T2 ...) :Tr body [definez-options] [defunz-options])
;
; A type is a keyword :T, or (T a1 ... ak) for a type with parameters (ZF);
; an argument may have several types.  The input contract IC is the
; conjunction of the argument types (all is dropped), the output contract OC
; is (Trp (f x1 ...)).  Generated:
;
;   - f by defunz; IC is its guard when every predicate in IC is guard
;     verified (a quantified predicate is a defun-sk, which is not), and
;     then the guards are verified when possible (body contracts)
;   - f-contract: (implies IC OC), with :function-contract-hints; induction
;     on f when f is recursive
;   - the signature, in zsig-table
;
; THE HOOK FOR :GEN-SET.  (zdomain fn wrld) returns the domain set of fn, built
; from the name$type sets of its argument types (zify's :dom), or refuses
; when an argument type was not proved to be a set.
;
; The tables ztype-table and zsig-table have guards that check their entries
; against the events that justify them.

(include-book "orders")

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
;;; Basic set facts
;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Sets of argument lists end in (singleton nil).  The executable counterpart of
; singleton cannot run (pair is constrained), and ACL2's attempt to evaluate
; (singleton nil) leaves a hidden comment in its place, which blocks all
; rules.  So singleton is disabled, with its executable counterpart, and
; reasoned about by in-singleton.  Likewise insert and union2.

(defthmz in-singleton
  (equal (in a (singleton x))
         (equal a x))
  :hints (("Goal" :in-theory (enable singleton))))

(defthmz singleton-not-0
  (not (equal (singleton x) 0))
  :hints (("Goal" :in-theory (enable singleton))))

(defthmz in-insert
  (equal (in a (insert x s))
         (or (equal a x) (in a s)))
  :hints (("Goal" :in-theory (enable insert))))

(in-theory (disable singleton (:e singleton) insert (:e insert) (:e union2)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
;;; Utilities
;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defun ztype-name (name suffix)

; Name with suffix, in the package of name unless that is ACL2 or
; COMMON-LISP (for types registered from built-in predicates), when it is in
; ZF.

  (declare (xargs :mode :program))
  (if (member-equal (symbol-package-name name) '("ACL2" "COMMON-LISP"))
      (intern$ (concatenate 'string (symbol-name name) suffix) "ZF")
    (packn-pos (list name suffix) name)))

(defun fresh-var (v avoid)
  (declare (xargs :mode :program))
  (if (member-eq v avoid)
      (fresh-var (packn-pos (list v '-) v) avoid)
    v))

(defun conj-hyps (hyps concl)
  (declare (xargs :mode :program))
  (cond ((endp hyps) concl)
        ((endp (cdr hyps)) `(implies ,(car hyps) ,concl))
        (t `(implies (and ,@hyps) ,concl))))

(defun trans-or-fail (x wrld)
  (declare (xargs :mode :program))
  (mv-let (erp val)
    (acl2::translate-cmp x t t t 'ztype wrld (acl2::default-state-vars nil))
    (if erp :fail val)))

(defun trans-list-or-fail (xs wrld)
  (declare (xargs :mode :program))
  (if (endp xs)
      nil
    (let ((a (trans-or-fail (car xs) wrld))
          (r (trans-list-or-fail (cdr xs) wrld)))
      (if (or (eq a :fail) (eq r :fail)) :fail (cons a r)))))

; Props.  Defthmz adds the props of the functions in a theorem's formula
; (zq-theorem-props).  A proof by a witness also needs the props of the
; witness (for example a cartesian needs the props of its images), which the
; formula need not mention.  With-props-of adds the props of the given terms
; to a defthmz event, or to the :props of a table entry.

(defun props-of-terms (terms wrld)
  (declare (xargs :mode :program))
  (if (or (atom terms) (eq terms :fail))
      nil
    (union-eq (zq-theorem-props (car terms) wrld)
              (props-of-terms (cdr terms) wrld))))

(defun witness-args (ws)
  (declare (xargs :mode :program))
  (cond ((atom ws) nil)
        ((and (consp (car ws)) (eq (car (car ws)) :tuple))
         (append (cdr (car ws)) (witness-args (cdr ws))))
        (t (cons (car ws) (witness-args (cdr ws))))))

(defun witness-terms (hints)

; The terms in (witness ...) hints.

  (declare (xargs :mode :program))
  (cond ((atom hints) nil)
        ((and (consp (car hints)) (eq (car (car hints)) 'witness))
         (append (witness-args (cdr (car hints)))
                 (witness-terms (cdr hints))))
        (t (witness-terms (cdr hints)))))

(defmacro with-props-of (terms event &optional table)

; Terms are untranslated; they are translated when the event is expanded.

  `(make-event
    (let ((props (props-of-terms (trans-list-or-fail ',terms (w state))
                                 (w state))))
      (value ,(if table
                  `(list 'table (nth 1 ',event) (nth 2 ',event)
                         (list 'quote
                               (append (cadr (nth 3 ',event))
                                       (list (cons :props
                                                   (remove-eq 'zfc props))))))
                `(append ',event
                         (list :props
                               (cons 'zfc
                                     (remove-eq 'zfc
                                                (union-eq
                                                 props
                                                 (cadr (assoc-keyword
                                                        :props
                                                        (nthcdr 3 ',event)))))))))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
;;; The type table
;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; ztype-table: name -> alist with keys, in this order,
;   :predicate  p, called (p x . params)
;   :formals    (x . params)
;   :is-set     t if proved to be a set
;   :type-fn    name$type when :is-set, else nil
;   :hyps       translated hypotheses on the params under which it is a set
;   :props      props (other than zfc) of name$type-in

(defun ztype-entry (name wrld)
  (declare (xargs :mode :program))
  (cdr (assoc-eq name (table-alist 'ztype-table wrld))))

(defun ztype-get (key name wrld)
  (declare (xargs :mode :program))
  (cdr (assoc-eq key (ztype-entry name wrld))))

; A spec (a use of a type) is a type name or (name a1 ... ak).

(defun spec-name (spec)
  (declare (xargs :mode :program))
  (if (consp spec) (car spec) spec))

(defun spec-args (spec)
  (declare (xargs :mode :program))
  (if (consp spec) (cdr spec) nil))

(defun spec-check (spec wrld)

; Nil if spec names a type with the right number of arguments, else a
; message.

  (declare (xargs :mode :program))
  (let* ((name (spec-name spec))
         (entry (and (symbolp name) (ztype-entry name wrld)))
         (n (len (cdr (cdr (assoc-eq :formals entry))))))
    (cond ((not entry)
           (msg "~x0 is not a type (see deftypez and register-typez)." spec))
          ((not (equal (len (spec-args spec)) n))
           (msg "The type ~x0 has ~x1 parameter~#2~[~/s~], but ~x3 gives ~
                 ~x4."
                name n (if (= n 1) 0 1) spec (len (spec-args spec))))
          (t nil))))

(defun spec-call (spec v wrld)

; The predicate of spec applied to the term v.

  (declare (xargs :mode :program))
  (list* (ztype-get :predicate (spec-name spec) wrld) v (spec-args spec)))

(defun spec-set (spec wrld)

; (mv set-p set-term hyps): when the type is a set, its set and its hyps
; (translated), instantiated with the arguments of spec.

  (declare (xargs :mode :program))
  (let* ((name (spec-name spec))
         (params (cdr (ztype-get :formals name wrld)))
         (fn (ztype-get :type-fn name wrld)))
    (if fn
        (mv t (cons fn (spec-args spec))
            (acl2::sublis-var-lst (pairlis$ params (spec-args spec))
                                  (ztype-get :hyps name wrld)))
      (mv nil nil nil))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
;;; Type expressions
;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defun texp-constant-p (e)
  (declare (xargs :mode :program))
  (or (and (consp e) (eq (car e) 'quote))
      (acl2-numberp e) (stringp e) (characterp e)
      (eq e t) (eq e nil) (keywordp e)))

(defun self-ref-p (e self)
  (declare (xargs :mode :program))
  (or (eq e (car self))
      (and (consp e) (eq (car e) (car self)))))

(mutual-recursion

(defun texp-pred (e v self params top wrld)

; (mv msg term): the predicate of type expression e at the term v.  Self is
; (name . predicate) for the type being defined; top is t at the top of the
; expression (where listof is allowed).

  (declare (xargs :mode :program))
  (cond
   ((texp-constant-p e) (mv nil `(equal ,v ,e)))
   ((self-ref-p e self)
    (if (equal (spec-args e) params)
        (mv nil `(,(cdr self) ,v ,@params))
      (mv (msg "A recursive use of ~x0 must have the parameters ~x1, but ~
                ~x2 does not." (car self) params e)
          nil)))
   ((and (consp e) (member-eq (car e) '(oneof or anyof)))
    (mv-let (m terms)
      (texp-pred-lst (cdr e) v self params wrld)
      (mv m (cons 'or terms))))
   ((and (consp e) (eq (car e) 'cons) (= (len e) 3))
    (mv-let (m1 t1)
      (texp-pred (cadr e) `(car ,v) self params nil wrld)
      (mv-let (m2 t2)
        (texp-pred (caddr e) `(cdr ,v) self params nil wrld)
        (mv (or m1 m2) `(and (consp ,v) ,t1 ,t2)))))
   ((and (consp e) (member-eq (car e) '(enum member)) (= (len e) 2))
    (mv nil `(if (member-equal ,v ,(cadr e)) t nil)))
   ((and (consp e) (eq (car e) 'listof) (= (len e) 2))
    (if (not top)
        (mv (msg "Listof is allowed only at the top of a type expression, ~
                  but ~x0 is not." e)
            nil)
      (mv-let (m t1)
        (texp-pred (cadr e) `(car ,v) self params nil wrld)
        (mv m `(or (equal ,v nil)
                   (and (consp ,v) ,t1 (,(cdr self) (cdr ,v) ,@params)))))))
   ((and (consp e) (eq (car e) 'elementof) (= (len e) 2))
    (mv nil `(in ,v ,(cadr e))))
   ((and (consp e) (eq (car e) 'subsetof) (= (len e) 2))
    (let ((y (fresh-var 'y (cons v params))))
      (mv-let (m t1)
        (texp-pred (cadr e) y self params nil wrld)
        (mv m `(forall ,y (implies (in ,y ,v) ,t1))))))
   ((and (symbolp (spec-name e)) (null (spec-check e wrld)))
    (mv nil (spec-call e v wrld)))
   ((symbolp (spec-name e))
    (mv (spec-check e wrld) nil))
   (t (mv (msg "~x0 is not a type expression." e) nil))))

(defun texp-pred-lst (es v self params wrld)
  (declare (xargs :mode :program))
  (if (endp es)
      (mv nil nil)
    (mv-let (m1 t1)
      (texp-pred (car es) v self params nil wrld)
      (mv-let (m2 ts)
        (texp-pred-lst (cdr es) v self params wrld)
        (mv (or m1 m2) (cons t1 ts))))))
)

(defun enum-set (vals)
  (declare (xargs :mode :program))
  (cond ((endp vals) 0)
        ((endp (cdr vals)) `(singleton ',(car vals)))
        (t `(insert ',(car vals) ,(enum-set (cdr vals))))))

(defun union2-all (terms)
  (declare (xargs :mode :program))
  (cond ((endp terms) 0)
        ((endp (cdr terms)) (car terms))
        (t `(union2 ,(car terms) ,(union2-all (cdr terms))))))

(mutual-recursion

(defun texp-set (e self wrld)

; (mv set hyps): a set term whose elements are those of type expression e,
; and translated hyps under which that is so; set is nil if none is known (a
; component not proved to be a set, recursion, enum of a non-constant list).

  (declare (xargs :mode :program))
  (cond
   ((texp-constant-p e)
    (mv `(singleton ,e) nil))
   ((self-ref-p e self)
    (mv nil nil))
   ((and (consp e) (member-eq (car e) '(oneof or anyof)))
    (mv-let (ok sets hyps)
      (texp-set-lst (cdr e) self wrld)
      (mv (and ok (union2-all sets)) hyps)))
   ((and (consp e) (eq (car e) 'cons) (= (len e) 3))
    (mv-let (s1 h1)
      (texp-set (cadr e) self wrld)
      (mv-let (s2 h2)
        (texp-set (caddr e) self wrld)
        (mv (and s1 s2 `(cartesian ,s1 ,s2)) (union-equal h1 h2)))))
   ((and (consp e) (member-eq (car e) '(enum member)) (= (len e) 2)
         (consp (cadr e)) (eq (car (cadr e)) 'quote)
         (true-listp (cadr (cadr e))))
    (mv (enum-set (cadr (cadr e))) nil))
   ((and (consp e) (eq (car e) 'elementof) (= (len e) 2))
    (mv (cadr e) nil))
   ((and (consp e) (eq (car e) 'subsetof) (= (len e) 2))
    (mv-let (s1 h1)
      (texp-set (cadr e) self wrld)
      (mv (and s1 `(powerset ,s1)) h1)))
   ((and (symbolp (spec-name e)) (null (spec-check e wrld)))
    (mv-let (set-p set hyps)
      (spec-set e wrld)
      (mv (and set-p set) hyps)))
   (t (mv nil nil))))

(defun texp-set-lst (es self wrld)

; (mv ok sets hyps); ok is nil if a component has no set.

  (declare (xargs :mode :program))
  (if (endp es)
      (mv t nil nil)
    (mv-let (s1 h1)
      (texp-set (car es) self wrld)
      (mv-let (ok ss hs)
        (texp-set-lst (cdr es) self wrld)
        (mv (and s1 ok) (cons s1 ss) (union-equal h1 hs))))))
)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
;;; The is-set events, shared by deftypez and register-typez
;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defun is-set-events (name pred formals hyps hints props wterms)
  (declare (xargs :mode :program))
  (let* ((x (car formals))
         (params (cdr formals))
         (s (fresh-var 's formals))
         (is-set (ztype-name name "$IS-SET"))
         (holds (ztype-name name "$IS-SET-HOLDS"))
         (type-fn (ztype-name name "$TYPE"))
         (type-in (ztype-name name "$TYPE-IN")))
    `((defunz ,is-set ,params
        (exists ,s (forall ,x (equal (in ,x ,s) (,pred ,@formals))))
        :skolem-name ,type-fn)
      (with-props-of
       ,wterms
       (defthmz ,holds
         ,(conj-hyps hyps `(,is-set ,@params))
         ,@(and hints `(:hints ,hints))
         ,@(and props `(:props ,props))))
      (with-props-of
       ,wterms
       (defthmz ,type-in
         ,(conj-hyps hyps `(equal (in ,x (,type-fn ,@params))
                                  (,pred ,@formals)))
         :hints (("Goal" :use ,holds :in-theory (e/d (,is-set) (,pred ,holds)))
                 (witness ,x))
         ,@(and props `(:props ,props)))))))

(defun table-event (name pred formals is-set hyps props wterms)
  (declare (xargs :mode :program))
  `(with-props-of
    ,(and is-set wterms)
    (table ztype-table ',name
           '((:predicate . ,pred)
             (:formals . ,formals)
             (:is-set . ,is-set)
             (:type-fn . ,(and is-set (ztype-name name "$TYPE")))
             (:hyps . ,hyps)
             ,@(and is-set props `((:extra-props . ,props)))))
    :table))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
;;; Deftypez and register-typez
;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defun deftypez-fn (head texp opts ctx state)
  (declare (xargs :mode :program :stobjs state))
  (let* ((wrld (w state))
         (name (if (consp head) (car head) head))
         (params (if (consp head) (cdr head) nil))
         (x 'x)
         (formals (cons x params))
         (pred (and (symbolp name) (ztype-name name "P"))))
    (cond
     ((not (and (symbolp name) name (symbol-listp params)
                (no-duplicatesp-eq formals)))
      (er soft ctx
          "Deftypez takes a name or (name p1 ... pk), with distinct variables ~
           p1 ... pk other than ~x0, but got ~x1."
          x head))
     ((not (and (keyword-value-listp opts)
                (subsetp-eq (evens opts)
                            '(:satisfies :is-set :hyps :hints :props))))
      (er soft ctx
          "The options of deftypez are :satisfies, :is-set, :hyps, :hints and ~
           :props, but got ~x0."
          opts))
     ((ztype-entry name wrld)
      (er soft ctx "~x0 is already a type." name))
     (t
      (let ((satisfies (cadr (assoc-keyword :satisfies opts)))
            (is-set (cadr (assoc-keyword :is-set opts)))
            (u-hyps (cadr (assoc-keyword :hyps opts)))
            (u-hints (cadr (assoc-keyword :hints opts)))
            (props (cadr (assoc-keyword :props opts))))
        (mv-let (m body0)
          (texp-pred texp x (cons name pred) params t wrld)
          (if m
              (er soft ctx "~@0" m)
            (er-let* ((uhyps (acl2::translate-term-lst u-hyps t t t ctx wrld
                                                       state)))
              (mv-let (set0 thyps)
                (texp-set texp (cons name pred) wrld)
                (let* ((sub (ztype-name name "$SUB"))
                       (set-term (and set0 (if satisfies
                                               (cons sub params)
                                             set0)))
                       (hyps (union-equal thyps uhyps))
                       (body (if satisfies `(and ,body0 ,satisfies) body0))
                       (lemma (ztype-name name "$WITNESS-IN"))
                       (auto-hints
                        (and set-term
                             `(("Goal" :in-theory (e/d (,lemma) (,pred)))
                               (witness ,set-term))))
                       (hints (or u-hints auto-hints))
                       (wterms (witness-terms hints)))
                  (cond
                   ((and is-set (null hints))
                    (er soft ctx
                        "~x0 is declared :is-set t, but its proof obligation, ~
                         (exists s (forall x (equal (in x s) ~x1))), cannot be ~
                         proved automatically: ~x2 is not built from types ~
                         that are sets.  Give :hints for it, for example ~
                         (witness S) for a set S whose elements are those of ~
                         the type."
                        name (cons pred formals) texp))
                   (t
                    (value
                     (append
                      (if (zq-has-quantifier body)
                          `((defunz ,pred ,formals ,body))
                        `((defunz ,pred ,formals
                            (declare (xargs :guard t :verify-guards nil))
                            ,body)
                          (make-event
                           '(:or (verify-guards ,pred)
                                 (value-triple :guards-not-verified)))))
                      (and is-set satisfies set0 (null u-hints)
                           `((defunz ,sub ,params (zsub ,x ,set0 ,satisfies)
                               :gen-in t)
                             (in-theory (disable ,sub (:e ,sub)))))
                      ; The automatic proof: first the membership of the set
                      ; that texp denotes, then the obligation by witness.
                      (and is-set (null u-hints) set-term
                           `((with-props-of
                              (,set-term)
                              (defthmdz ,lemma
                                ,(conj-hyps hyps
                                            `(equal (in ,x ,set-term)
                                                    (,pred ,@formals)))
                                :hints (,@(and (not (quant-form-p body))
                                               `(("Goal" :in-theory
                                                  (enable ,pred))))
                                        ,@(and (zq-has-quantifier body)
                                               '((quant-rewrite))))))))
                      (and is-set
                           (is-set-events name pred formals hyps hints props
                                          wterms))
                      (list (table-event name pred formals (and is-set t) hyps
                                         props wterms))
                      `((value-triple ',name))))))))))))))))

(defmacro deftypez (head texp &rest opts)
  `(make-event
    (er-let* ((evs (deftypez-fn ',head ',texp ',opts 'deftypez state)))
      (value (cons 'progn evs)))))

(defun register-typez-fn (name opts ctx state)
  (declare (xargs :mode :program :stobjs state))
  (let* ((wrld (w state))
         (pred (cadr (assoc-keyword :predicate opts)))
         (params (cadr (assoc-keyword :params opts)))
         (formals (cons 'x params))
         (is-set (cadr (assoc-keyword :is-set opts)))
         (u-hyps (cadr (assoc-keyword :hyps opts)))
         (hints (cadr (assoc-keyword :hints opts)))
         (props (cadr (assoc-keyword :props opts))))
    (cond
     ((not (and (keyword-value-listp opts)
                (subsetp-eq (evens opts)
                            '(:predicate :params :is-set :hyps :hints
                                         :props))))
      (er soft ctx
          "The options of register-typez are :predicate, :params, :is-set, ~
           :hyps, :hints and :props, but got ~x0."
          opts))
     ((not (and (symbolp name) (symbol-listp params)
                (no-duplicatesp-eq formals)))
      (er soft ctx "Bad name or :params: ~x0, ~x1." name params))
     ((not (and (symbolp pred) (function-symbolp pred wrld)
                (equal (len (formals pred wrld)) (len formals))))
      (er soft ctx
          "The :predicate of ~x0 must be a function of ~x1 argument~#2~[~/s~]."
          name (len formals) (if (= (len formals) 1) 0 1)))
     ((ztype-entry name wrld)
      (er soft ctx "~x0 is already a type." name))
     ((and is-set (null hints))
      (er soft ctx
          "Register-typez ~x0 :is-set t needs :hints for its proof obligation, ~
           for example (witness S)."
          name))
     (t
      (er-let* ((hyps (acl2::translate-term-lst u-hyps t t t ctx wrld state)))
        (let ((wterms (witness-terms hints)))
          (value
           (append (and is-set
                        (is-set-events name pred formals hyps hints props
                                       wterms))
                   (list (table-event name pred formals (and is-set t) hyps
                                      props wterms))
                   `((value-triple ',name))))))))))

(defmacro register-typez (name &rest opts)
  `(make-event
    (er-let* ((evs (register-typez-fn ',name ',opts 'register-typez state)))
      (value (cons 'progn evs)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
;;; Subtypes and disjointness, as defdata-subtype and defdata-disjoint
;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defun subtype-event (t1 t2 kind hints wrld)
  (declare (xargs :mode :program))
  (let ((m (or (spec-check t1 wrld) (spec-check t2 wrld))))
    (cond
     (m (mv m nil))
     ((or (consp t1) (consp t2))
      (mv "Subtypes and disjointness are for types without parameters." nil))
     (t
      (let ((p1 (spec-call t1 'x wrld))
            (p2 (spec-call t2 'x wrld)))
        (mv nil
            `(defthmz ,(packn-pos (list t1 (if (eq kind :subtype)
                                               '-is-subtype-of-
                                             '-is-disjoint-with-)
                                        t2)
                                  t1)
               (implies ,p1 ,(if (eq kind :subtype) p2 `(not ,p2)))
               ,@(and hints `(:hints ,hints))
               :rule-classes :forward-chaining)))))))

(defmacro defdata-subtypez (t1 t2 &key hints)
  `(make-event
    (mv-let (m ev)
      (subtype-event ',t1 ',t2 :subtype ',hints (w state))
      (if m (er soft 'defdata-subtypez "~@0" m) (value ev)))))

(defmacro defdata-disjointz (t1 t2 &key hints)
  `(make-event
    (mv-let (m ev)
      (subtype-event ',t1 ',t2 :disjoint ',hints (w state))
      (if m (er soft 'defdata-disjointz "~@0" m) (value ev)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
;;; Definez, as definec
;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defun keyword-type-to-spec (k)

; :nat -> nat, in ZF, as definec interns type keywords in the current package.

  (declare (xargs :mode :program))
  (if (keywordp k)
      (intern$ (symbol-name k) "ZF")
    k))

(defun type-items (rest)

; The leading types of rest: keywords and lists (name a ...).

  (declare (xargs :mode :program))
  (if (and (consp rest) (or (keywordp (car rest)) (consp (car rest))))
      (cons (keyword-type-to-spec (car rest)) (type-items (cdr rest)))
    nil))

(defun parse-typed-args (args)

; (mv msg tfs): args is (x1 type ... type x2 type ...); tfs is ((x1 spec
; ...) ...).

  (declare (xargs :mode :program))
  (cond
   ((endp args) (mv nil nil))
   ((not (and (symbolp (car args)) (not (keywordp (car args)))))
    (mv (msg "Expected an argument name, but got ~x0." (car args)) nil))
   (t
    (let ((specs (type-items (cdr args))))
      (if (null specs)
          (mv (msg "The argument ~x0 has no type." (car args)) nil)
        (mv-let (m more)
          (parse-typed-args (nthcdr (1+ (len specs)) args))
          (mv m (cons (cons (car args) specs) more))))))))

(defun specs-check (specs wrld)
  (declare (xargs :mode :program))
  (and (consp specs)
       (or (spec-check (car specs) wrld)
           (specs-check (cdr specs) wrld))))

(defun specs-args (specs)
  (declare (xargs :mode :program))
  (if (endp specs)
      nil
    (append (spec-args (car specs)) (specs-args (cdr specs)))))

(defun check-tformals (tfs seen params wrld)

; Nil or a message.  The arguments of a type may mention only earlier
; arguments and the params.

  (declare (xargs :mode :program))
  (if (endp tfs)
      nil
    (let* ((v (car (car tfs)))
           (specs (cdr (car tfs))))
      (or (specs-check specs wrld)
          (let ((targs (trans-or-fail (cons 'list (specs-args specs)) wrld)))
            (cond
             ((eq targs :fail)
              (msg "The type arguments of ~x0 do not translate." v))
             ((not (subsetp-eq (acl2::all-vars targs) (append seen params)))
              (msg "The types of ~x0 mention ~&1, but a type may mention ~
                    only earlier arguments and the :params."
                   v (set-difference-eq (acl2::all-vars targs)
                                        (append seen params))))
             (t (check-tformals (cdr tfs) (cons v seen) params wrld))))))))

(defun spec-calls-for (v specs wrld)
  (declare (xargs :mode :program))
  (cond ((endp specs) nil)
        ((eq (spec-name (car specs)) 'all) (spec-calls-for v (cdr specs) wrld))
        (t (cons (spec-call (car specs) v wrld)
                 (spec-calls-for v (cdr specs) wrld)))))

(defun tformals-ic (tfs wrld)

; The conjuncts of the input contract; all is dropped, as in definec.

  (declare (xargs :mode :program))
  (if (endp tfs)
      nil
    (append (spec-calls-for (car (car tfs)) (cdr (car tfs)) wrld)
            (tformals-ic (cdr tfs) wrld))))

(defun all-guard-verified-p (terms wrld)
  (declare (xargs :mode :program))
  (or (endp terms)
      (and (eq (acl2::symbol-class (car (car terms)) wrld)
               :common-lisp-compliant)
           (all-guard-verified-p (cdr terms) wrld))))

(defun definez-fn (name args ret rest ctx state)
  (declare (xargs :mode :program :stobjs state))
  (let ((wrld (w state)))
    (mv-let (m0 tformals)
      (parse-typed-args args)
      (mv-let (dcls body opts)
        (zq-split-defunz rest)
        (let* ((ret (keyword-type-to-spec ret))
               (vars (strip-cars tformals))
               (fch (cadr (assoc-keyword :function-contract-hints opts)))
               (skip-fc (cadr (assoc-keyword :skip-function-contractp opts)))
               (bch (cadr (assoc-keyword :body-contracts-hints opts)))
               (params (cadr (assoc-keyword :params opts)))
               (opts (zq-remove-keywords '(:function-contract-hints
                                           :skip-function-contractp
                                           :body-contracts-hints :params)
                                         opts))
               (m (or m0
                      (and (not (keyword-value-listp opts))
                           (msg "After the body, only keyword options: ~x0."
                                opts))
                      (and (not (and (symbol-listp params)
                                     (subsetp-eq params vars)))
                           (msg "The :params ~x0 must be arguments of ~x1."
                                params name))
                      (check-tformals tformals nil params wrld)
                      (spec-check ret wrld))))
          (if m
              (er soft ctx "~@0" m)
            (let* ((ic-list (tformals-ic tformals wrld))
                   (ic (cond ((null ic-list) t)
                             ((null (cdr ic-list)) (car ic-list))
                             (t `(and ,@ic-list))))
                   (oc (if (eq (spec-name ret) 'all)
                           t
                         (spec-call ret (cons name vars) wrld)))
                   (guard-p (and ic-list (all-guard-verified-p ic-list wrld)))
                   (recursive (and (consp body)
                                   (member-eq name (acl2::all-fnnames1
                                                    nil body nil))))
                   (contract (packn-pos (list name '-contract) name)))
              (value
               (append
                `((defunz ,name ,vars
                    ,@(and guard-p
                           `((declare (xargs :guard ,ic :verify-guards nil))))
                    ,@(and (not (zsub-form-p body))
                           (not (zimg-form-p body))
                           `((declare (ignorable ,@vars))))
                    ,@dcls ,body ,@opts))
                (and guard-p
                     `((make-event
                        '(:or (verify-guards ,name
                                ,@(and bch `(:hints ,bch)))
                              (value-triple :body-contracts-failed)))))
                (if (eq oc t)
                    '((value-triple :trivial-contract-thm))
                  `((,@(if skip-fc '(skip-proofs) '(progn))
                     (defthmz ,contract
                       ,(if (eq ic t) oc `(implies ,ic ,oc))
                       ,@(cond (fch `(:hints ,fch))
                               (recursive
                                `(:hints (("Goal" :induct (,name ,@vars)))))
                               (t nil))))))
                `((table zsig-table ',name
                         '((:formals . ,vars)
                           (:types . ,(strip-cdrs tformals))
                           (:params . ,params)
                           (:ret . ,ret)
                           (:contract . ,(and (not (eq oc t)) contract))))
                  (value-triple ',name)))))))))))

(defmacro definez (name args ret &rest rest)
  `(make-event
    (er-let* ((evs (definez-fn ',name ',args ',ret ',rest 'definez state)))
      (value (cons 'progn evs)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
;;; The hook for :gen-set
;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; (zdomain+ fn params wrld) returns (mv msg info).  The params are formals of
; fn held fixed, together with the :params of its signature; the domain is
; over the other formals.  If msg is nil, info is an alist:
;
;   :dom    the domain set: for one domain argument v of type T,
;           (T$type . args); for several, the set of their argument lists, as
;           in zify*: (cartesian S1 (cartesian S2 ... (singleton nil))), or a
;           dependent sum (union (zimg v S (zimg tl D (cons v tl)))) when a
;           type depends on an earlier argument
;   :var    a variable for an element of :dom
;   :args   the arguments of fn, as terms over :var and the params
;   :params the params
;   :hyps   hypotheses under which :dom is the domain (the types' hyps; those
;           that mention domain arguments are quantified over them)
;   :props  the props of the T$type-in rules
;   :graph  (zimg var dom (cons var (fn . args)))
;   :zify   (zify fn$graph fn :dom dom), when the one domain argument is the
;           first formal and the others are params, as zify expects; else nil
;
; Otherwise msg says why not: an argument has a type that was not proved to be
; a set, or several types.

(defun mentions-p (v tfs)
  (declare (xargs :mode :program))
  (and (consp tfs)
       (or (member-eq v (acl2::all-vars1-lst (specs-args (cdr (car tfs)))
                                             nil))
           (mentions-p v (cdr tfs)))))

(defun zdomain-tail (tfs wrld)

; (mv msg dom hyps), tfs being ((v spec ...) ...) for the domain arguments.

  (declare (xargs :mode :program))
  (if (endp tfs)
      (mv nil '(singleton nil) nil)
    (let* ((v (car (car tfs)))
           (specs (cdr (car tfs))))
      (if (not (and (consp specs) (null (cdr specs))))
          (mv (msg "cannot zify: the argument ~x0 has several types, ~x1.  ~
                    Define their intersection with deftypez." v specs)
              nil nil)
        (mv-let (set-p set hyps)
          (spec-set (car specs) wrld)
          (if (not set-p)
              (mv (msg "cannot zify: the domain is not known to be a set.  ~
                        The argument ~x0 has type ~x1, which was not proved ~
                        to be a set (deftypez :is-set t)."
                       v (car specs))
                  nil nil)
            (mv-let (m dom-rest hyps-rest)
              (zdomain-tail (cdr tfs) wrld)
              (if m
                  (mv m nil nil)
                (mv nil
                    (if (mentions-p v (cdr tfs))
                        (let ((tl (fresh-var 'tl (strip-cars tfs))))
                          `(union (zimg ,v ,set
                                        (zimg ,tl ,dom-rest (cons ,v ,tl)))))
                      `(cartesian ,set ,dom-rest))
                    (append hyps hyps-rest))))))))))

(defun tfs-for (vs tfs)
  (declare (xargs :mode :program))
  (cond ((endp tfs) nil)
        ((member-eq (car (car tfs)) vs) (cons (car tfs) (tfs-for vs (cdr tfs))))
        (t (tfs-for vs (cdr tfs)))))

(defun zdomain-hyps (hyps dvars tfs wrld)
  (declare (xargs :mode :program))
  (if (endp hyps)
      nil
    (let ((vs (intersection-eq (acl2::all-vars (car hyps)) dvars)))
      (cons (if vs
                `(forall ,vs (implies (and ,@(tformals-ic (tfs-for vs tfs)
                                                          wrld))
                                      ,(car hyps)))
              (car hyps))
            (zdomain-hyps (cdr hyps) dvars tfs wrld)))))

(defun zdomain-args (vars params v unary)
  (declare (xargs :mode :program))
  (cond ((endp vars) nil)
        ((member-eq (car vars) params)
         (cons (car vars) (zdomain-args (cdr vars) params v unary)))
        (unary (cons v (zdomain-args (cdr vars) params v unary)))
        (t (cons `(car ,v) (zdomain-args (cdr vars) params `(cdr ,v) unary)))))

(defun domain-tfs (vars types params)
  (declare (xargs :mode :program))
  (cond ((endp vars) nil)
        ((member-eq (car vars) params) (domain-tfs (cdr vars) (cdr types) params))
        (t (cons (cons (car vars) (car types))
                 (domain-tfs (cdr vars) (cdr types) params)))))

(defun tfs-props (tfs wrld)
  (declare (xargs :mode :program))
  (if (endp tfs)
      nil
    (union-eq (ztype-get :props (spec-name (cadr (car tfs))) wrld)
              (tfs-props (cdr tfs) wrld))))

(defun zdomain+ (fn params wrld)
  (declare (xargs :mode :program))
  (let ((sig (cdr (assoc-eq fn (table-alist 'zsig-table wrld)))))
    (if (null sig)
        (mv (msg "~x0 has no signature: define it with definez, giving the ~
                  type of each argument."
                 fn)
            nil)
      (let* ((vars (cdr (assoc-eq :formals sig)))
             (types (cdr (assoc-eq :types sig)))
             (params (union-eq (cdr (assoc-eq :params sig))
                               (and (symbol-listp params) params)))
             (tfs (domain-tfs vars types params))
             (dvars (strip-cars tfs))
             (v (fresh-var 'p vars))
             (unary (and (consp dvars) (null (cdr dvars)))))
        (cond
         ((not (subsetp-eq params vars))
          (mv (msg "The parameters ~x0 must be formals of ~x1." params fn)
              nil))
         ((check-tformals tfs nil params wrld)
          (mv (check-tformals tfs nil params wrld) nil))
         (t
          (mv-let (m dom hyps)
            (zdomain-tail tfs wrld)
            (if m
                (mv m nil)
              (let* ((dom (if unary (cadr dom) dom))
                     (args (zdomain-args vars params v unary)))
                (mv nil
                    `((:dom . ,dom)
                      (:var . ,v)
                      (:args . ,args)
                      (:params . ,params)
                      (:hyps . ,(zdomain-hyps hyps dvars tfs wrld))
                      (:props . ,(tfs-props tfs wrld))
                      (:graph . (zimg ,v ,dom (cons ,v (,fn ,@args))))
                      (:zify . ,(and unary (eq (car vars) (car dvars))
                                     `(zify ,(ztype-name fn "$GRAPH") ,fn
                                            :dom ,dom))))))))))))))

(defun zdomain (fn wrld)
  (declare (xargs :mode :program))
  (zdomain+ fn nil wrld))

(defmacro show-zdomain (fn &key params)
  `(make-event
    (mv-let (m info)
      (zdomain+ ',fn ',params (w state))
      (if m
          (er soft 'show-zdomain "~@0" m)
        (value `(value-triple ',info))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
;;; Table guards
;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; As zfc-table (base.lisp) and zq-table (quantifiers.lisp), each table checks
; its entries against the events that justify them.  A theorem is compared
; with its expected formula up to props: the hypotheses of the stored formula
; other than props ((p) or (force (p)) for keys p of zfc-table, which hold in
; ZF) must be the expected ones, and so must its conclusion.

(defun conjuncts (term)
  (declare (xargs :mode :program))
  (case-match term
    (('if a b ''nil) (append (conjuncts a) (conjuncts b)))
    (& (list term))))

(defun prop-call-p (h alist)
  (declare (xargs :mode :program))
  (case-match h
    (('force (p)) (and (symbolp p) (assoc-eq p alist) t))
    ((p) (and (symbolp p) (assoc-eq p alist) t))
    (& nil)))

(defun remove-prop-calls (hs alist)
  (declare (xargs :mode :program))
  (cond ((endp hs) nil)
        ((prop-call-p (car hs) alist) (remove-prop-calls (cdr hs) alist))
        (t (cons (car hs) (remove-prop-calls (cdr hs) alist)))))

(defun prop-names (hs alist)
  (declare (xargs :mode :program))
  (cond ((endp hs) nil)
        ((prop-call-p (car hs) alist)
         (cons (if (eq (car (car hs)) 'force) (car (cadr (car hs))) (car (car hs)))
               (prop-names (cdr hs) alist)))
        (t (prop-names (cdr hs) alist))))

(defun thm-props (thm wrld)
  (declare (xargs :mode :program))
  (let ((f (getpropc thm 'acl2::theorem nil wrld)))
    (case-match f
      (('implies h &) (prop-names (conjuncts h) (table-alist 'zfc-table wrld)))
      (& nil))))

(defun thm-matches (thm hyps concl wrld)
  (declare (xargs :mode :program))
  (let ((f (and (symbolp thm) (getpropc thm 'acl2::theorem nil wrld)))
        (alist (table-alist 'zfc-table wrld)))
    (and f
         (mv-let (hs c)
           (case-match f
             (('implies h c) (mv (remove-prop-calls (conjuncts h) alist) c))
             (& (mv nil f)))
           (and (equal c concl)
                (subsetp-equal hs hyps)
                (subsetp-equal hyps hs))))))

(defun ztype-table-guard (key val wrld)

; With :is-set t, name$type-in must be proved: under :hyps (and props),
; (equal (in x (name$type . params)) (pred x . params)); :props must be among
; its props.

  (declare (xargs :mode :program))
  (and
   (symbolp key)
   (alistp val)
   (member-equal (strip-cars val)
                 '((:predicate :formals :is-set :type-fn :hyps :props)
                   (:predicate :formals :is-set :type-fn :hyps :extra-props
                               :props)))
   (let ((pred (cdr (assoc-eq :predicate val)))
         (fmls (cdr (assoc-eq :formals val)))
         (is-set (cdr (assoc-eq :is-set val)))
         (type-fn (cdr (assoc-eq :type-fn val)))
         (hyps (cdr (assoc-eq :hyps val)))
         (props (append (cdr (assoc-eq :extra-props val))
                        (cdr (assoc-eq :props val)))))
     (and
      (symbol-listp fmls)
      (consp fmls)
      (no-duplicatesp-eq fmls)
      (symbolp pred)
      (function-symbolp pred wrld)
      (equal (len (formals pred wrld)) (len fmls))
      (pseudo-term-listp hyps)
      (subsetp-eq (acl2::all-vars1-lst hyps nil) (cdr fmls))
      (symbol-listp props)
      (if is-set
          (and (eq is-set t)
               (eq type-fn (ztype-name key "$TYPE"))
               (function-symbolp type-fn wrld)
               (thm-matches (ztype-name key "$TYPE-IN") hyps
                            `(equal (in ,(car fmls) (,type-fn ,@(cdr fmls)))
                                    (,pred ,@fmls))
                            wrld)
               (subsetp-eq props (thm-props (ztype-name key "$TYPE-IN") wrld)))
        (and (null type-fn) (null hyps) (null props)))))))

(defun all-true-consp (types)
  (declare (xargs :mode :program))
  (or (endp types)
      (and (true-listp (car types)) (consp (car types))
           (all-true-consp (cdr types)))))

(defun zsig-table-guard (key val wrld)

; The formals are those of the function, the types are types, and :contract,
; when not nil, is name-contract, proved: (implies IC OC).

  (declare (xargs :mode :program))
  (and
   (symbolp key)
   (alistp val)
   (equal (strip-cars val) '(:formals :types :params :ret :contract))
   (let* ((vars (cdr (assoc-eq :formals val)))
          (types (cdr (assoc-eq :types val)))
          (params (cdr (assoc-eq :params val)))
          (ret (cdr (assoc-eq :ret val)))
          (contract (cdr (assoc-eq :contract val))))
     (and
      (function-symbolp key wrld)
      (equal (formals key wrld) vars)
      (true-listp types)
      (equal (len types) (len vars))
      (all-true-consp types)
      (symbol-listp params)
      (subsetp-eq params vars)
      (null (check-tformals (pairlis$ vars types) nil params wrld))
      (null (spec-check ret wrld))
      (if (eq (spec-name ret) 'all)
          (null contract)
        (let* ((ic-list (trans-list-or-fail
                         (tformals-ic (pairlis$ vars types) wrld) wrld))
               (oc (trans-or-fail (spec-call ret (cons key vars) wrld) wrld)))
          (and (eq contract (packn-pos (list key '-contract) key))
               (not (eq ic-list :fail))
               (not (eq oc :fail))
               (thm-matches contract ic-list oc wrld))))))))

(table ztype-table nil nil
       :guard (acl2::strict-table-guard (ztype-table-guard key val world)))

(table zsig-table nil nil
       :guard (acl2::strict-table-guard (zsig-table-guard key val world)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
;;; Base types
;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; As in defdata's base: all (allp), nat (natp), boolean and bool (booleanp),
; integer (integerp).  Nat and boolean are sets.  All is not (it is a proper
; class, which is not proved here).  Integer is a set in ZF, but negative
; integers are encoded by ztriple and there is no set of them here yet.

(defun allp (x)
  (declare (xargs :guard t) (ignore x))
  t)

(register-typez all :predicate allp)

(register-typez nat :predicate natp
  :is-set t
  :hints ((witness (omega))))

(register-typez boolean :predicate booleanp
  :is-set t
  :hints ((witness (pair t nil))))

(register-typez bool :predicate booleanp
  :is-set t
  :hints ((witness (pair t nil))))

(register-typez integer :predicate integerp)
