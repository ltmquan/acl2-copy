; License: A 3-clause BSD license.  See the LICENSE file distributed with ACL2.

(in-package "ZF")

; Experiment: types for ACL2(zfc), following ACL2s (defdata, register-type,
; defdata-subtype, definec) in syntax and in what is generated, adapted to
; sets.
;
; TYPES.  As in defdata, a type has a name, say nat, and a predicate, natp,
; of one argument.  A type is a class {x : (namep x)} unless it is proved to
; be a set.
;
;   (deftypez name texp [:satisfies phi] [:is-set t] [:hints h] [:props ps])
;
; defines the predicate (namep x) from the type expression texp (the variable
; is x, as in defdata), with defunz, so the predicate may have quantifiers.
; As defdata's, a predicate without quantifiers has guard t, and its guards
; are verified when they can be, so that it can be used in guards (definez).
; Type expressions (compare defdata's):
;
;   'c, numbers, strings, t, nil     the constant
;   T                                a registered type
;   (oneof e1 ... en), (or ...), (anyof ...)
;   (cons e1 e2)                     conses
;   (enum L), (member L)             members of the list L
;   (listof e)                       true lists of e (the predicate is
;                                    recursive; at the top only)
;   name                             the type being defined (recursion)
;   (elementof S)                    elements of the set S, a term without
;                                    variables (ZF)
;   (subsetof e)                     sets of elements of e (ZF)
;
; and :satisfies phi (as in defdata) conjoins phi, a term over x.
;
; :IS-SET T.  The type is a set.  Then
;
;   name$is-set:  (exists s (forall x (equal (in x s) (namep x))))
;
; is defined (a defun-sk of no arguments, by defunz) with Skolem witness
; name$type, the proof obligation
;
;   name$is-set-holds:  (name$is-set)
;
; is proved, and then name$type is the set of the type:
;
;   name$type-in:  (equal (in x (name$type)) (namep x))
;
; The obligation is proved with :hints, or, for a type built from types that
; are sets, automatically: S, the set that the expression denotes, is built
; from the components' sets (union2 for oneof, cartesian for cons, insert for
; enum of a constant list, powerset for subsetof, S itself for elementof, and
; Comprehension, a generated name$sub, for :satisfies); name$witness-in,
; (equal (in x S) (namep x)), is proved, and the obligation follows by
; (witness S).  The props of the sets in the witness hints are added (see
; with-props-of); :props adds more.
;
; (register-typez name :predicate p [:is-set t :hints h :props ps])
; registers an existing predicate of one argument, as register-type does.
;
; (deftypez-subtype T1 T2) and (deftypez-disjoint T1 T2) prove
; T1-is-subtype-of-T2 and T1-is-disjoint-with-T2, as defdata-subtype and
; defdata-disjoint do.
;
; TYPED DEFINITIONS, as definec:
;
;   (definez f (x1 :T1 x2 :T2 ...) :Tr body [definez-options] [defunz-options])
;
; Types are type names (keywords :T, as in definec); an argument may have
; several.  The input contract IC is the conjunction of the argument types
; (all is dropped), the output contract OC is (Trp (f x1 ...)).  Generated:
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
; formula need not mention.  With-props-of adds the props of the given terms,
; and the extra props, to a defthmz event, or to the :props of a table entry.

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

(defmacro with-props-of (terms extra event &optional table)

; Terms are untranslated; they are translated when the event is expanded.

  `(make-event
    (let ((props (remove-eq 'zfc
                            (union-eq ',extra
                                      (props-of-terms
                                       (trans-list-or-fail ',terms (w state))
                                       (w state))))))
      (value ,(if table
                  `(list 'table (nth 1 ',event) (nth 2 ',event)
                         (list 'quote
                               (append (cadr (nth 3 ',event))
                                       (list (cons :props props)))))
                `(append ',event (list :props (cons 'zfc props))))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
;;; The type table
;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; ztype-table: name -> alist with keys, in this order,
;   :predicate  p, of one argument
;   :is-set     t if proved to be a set
;   :type-fn    name$type when :is-set, else nil
;   :props      props (other than zfc) of name$type-in

(defun ztype-entry (name wrld)
  (declare (xargs :mode :program))
  (cdr (assoc-eq name (table-alist 'ztype-table wrld))))

(defun ztype-get (key name wrld)
  (declare (xargs :mode :program))
  (cdr (assoc-eq key (ztype-entry name wrld))))

(defun type-check (name wrld)

; Nil if name is a type, else a message.

  (declare (xargs :mode :program))
  (if (and (symbolp name) (ztype-entry name wrld))
      nil
    (msg "~x0 is not a type (see deftypez and register-typez)." name)))

(defun type-call (name v wrld)
  (declare (xargs :mode :program))
  (list (ztype-get :predicate name wrld) v))

(defun type-set (name wrld)

; The set of the type, or nil.

  (declare (xargs :mode :program))
  (let ((fn (ztype-get :type-fn name wrld)))
    (and fn (list fn))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
;;; Type expressions
;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defun texp-constant-p (e)
  (declare (xargs :mode :program))
  (or (and (consp e) (eq (car e) 'quote))
      (acl2-numberp e) (stringp e) (characterp e)
      (eq e t) (eq e nil) (keywordp e)))

(mutual-recursion

(defun texp-pred (e v self top wrld)

; (mv msg term): the predicate of type expression e at the term v.  Self is
; (name . predicate) for the type being defined; top is t at the top of the
; expression (where listof is allowed).

  (declare (xargs :mode :program))
  (cond
   ((texp-constant-p e) (mv nil `(equal ,v ,e)))
   ((eq e (car self)) (mv nil `(,(cdr self) ,v)))
   ((and (consp e) (member-eq (car e) '(oneof or anyof)))
    (mv-let (m terms)
      (texp-pred-lst (cdr e) v self wrld)
      (mv m (cons 'or terms))))
   ((and (consp e) (eq (car e) 'cons) (= (len e) 3))
    (mv-let (m1 t1)
      (texp-pred (cadr e) `(car ,v) self nil wrld)
      (mv-let (m2 t2)
        (texp-pred (caddr e) `(cdr ,v) self nil wrld)
        (mv (or m1 m2) `(and (consp ,v) ,t1 ,t2)))))
   ((and (consp e) (member-eq (car e) '(enum member)) (= (len e) 2))
    (mv nil `(if (member-equal ,v ,(cadr e)) t nil)))
   ((and (consp e) (eq (car e) 'listof) (= (len e) 2))
    (if (not top)
        (mv (msg "Listof is allowed only at the top of a type expression, ~
                  but ~x0 is not." e)
            nil)
      (mv-let (m t1)
        (texp-pred (cadr e) `(car ,v) self nil wrld)
        (mv m `(or (equal ,v nil)
                   (and (consp ,v) ,t1 (,(cdr self) (cdr ,v))))))))
   ((and (consp e) (eq (car e) 'elementof) (= (len e) 2))
    (let ((ts (trans-or-fail (cadr e) wrld)))
      (if (or (eq ts :fail) (acl2::all-vars ts))
          (mv (msg "In ~x0, the set must be a term without variables." e)
              nil)
        (mv nil `(in ,v ,(cadr e))))))
   ((and (consp e) (eq (car e) 'subsetof) (= (len e) 2))
    (let ((y (if (eq v 'y) 'y1 'y)))
      (mv-let (m t1)
        (texp-pred (cadr e) y self nil wrld)
        (mv m `(forall ,y (implies (in ,y ,v) ,t1))))))
   ((and (symbolp e) (null (type-check e wrld)))
    (mv nil (type-call e v wrld)))
   ((symbolp e) (mv (type-check e wrld) nil))
   (t (mv (msg "~x0 is not a type expression." e) nil))))

(defun texp-pred-lst (es v self wrld)
  (declare (xargs :mode :program))
  (if (endp es)
      (mv nil nil)
    (mv-let (m1 t1)
      (texp-pred (car es) v self nil wrld)
      (mv-let (m2 ts)
        (texp-pred-lst (cdr es) v self wrld)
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

; A set term whose elements are those of type expression e, or nil if none is
; known (a component not proved to be a set, recursion, enum of a list that
; is not a constant).

  (declare (xargs :mode :program))
  (cond
   ((texp-constant-p e) `(singleton ,e))
   ((eq e (car self)) nil)
   ((and (consp e) (member-eq (car e) '(oneof or anyof)))
    (let ((sets (texp-set-lst (cdr e) self wrld)))
      (and (not (member-eq nil sets)) (union2-all sets))))
   ((and (consp e) (eq (car e) 'cons) (= (len e) 3))
    (let ((s1 (texp-set (cadr e) self wrld))
          (s2 (texp-set (caddr e) self wrld)))
      (and s1 s2 `(cartesian ,s1 ,s2))))
   ((and (consp e) (member-eq (car e) '(enum member)) (= (len e) 2)
         (consp (cadr e)) (eq (car (cadr e)) 'quote)
         (true-listp (cadr (cadr e))))
    (enum-set (cadr (cadr e))))
   ((and (consp e) (eq (car e) 'elementof) (= (len e) 2))
    (cadr e))
   ((and (consp e) (eq (car e) 'subsetof) (= (len e) 2))
    (let ((s1 (texp-set (cadr e) self wrld)))
      (and s1 `(powerset ,s1))))
   ((and (symbolp e) (null (type-check e wrld)))
    (type-set e wrld))
   (t nil)))

(defun texp-set-lst (es self wrld)
  (declare (xargs :mode :program))
  (if (endp es)
      nil
    (cons (texp-set (car es) self wrld)
          (texp-set-lst (cdr es) self wrld))))
)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
;;; The is-set events, shared by deftypez and register-typez
;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defun is-set-events (name pred hints props wterms)
  (declare (xargs :mode :program))
  (let ((is-set (ztype-name name "$IS-SET"))
        (holds (ztype-name name "$IS-SET-HOLDS"))
        (type-fn (ztype-name name "$TYPE"))
        (type-in (ztype-name name "$TYPE-IN")))
    `((defunz ,is-set ()
        (exists s (forall x (equal (in x s) (,pred x))))
        :skolem-name ,type-fn)
      (with-props-of
       ,wterms ,props
       (defthmz ,holds
         (,is-set)
         ,@(and hints `(:hints ,hints))))
      (with-props-of
       ,wterms ,props
       (defthmz ,type-in
         (equal (in x (,type-fn)) (,pred x))
         :hints (("Goal" :use ,holds :in-theory (e/d (,is-set) (,pred ,holds)))
                 (witness x)))))))

(defun table-event (name pred is-set props wterms)
  (declare (xargs :mode :program))
  `(with-props-of
    ,(and is-set wterms) ,(and is-set props)
    (table ztype-table ',name
           '((:predicate . ,pred)
             (:is-set . ,is-set)
             (:type-fn . ,(and is-set (ztype-name name "$TYPE")))))
    :table))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
;;; Deftypez and register-typez
;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defun deftypez-fn (name texp opts ctx state)
  (declare (xargs :mode :program :stobjs state))
  (let* ((wrld (w state))
         (pred (and (symbolp name) name (ztype-name name "P"))))
    (cond
     ((not (and (symbolp name) name))
      (er soft ctx
          "Deftypez takes the name of a type (types have no parameters), but ~
           got ~x0."
          name))
     ((not (and (keyword-value-listp opts)
                (subsetp-eq (evens opts)
                            '(:satisfies :is-set :hints :props))))
      (er soft ctx
          "The options of deftypez are :satisfies, :is-set, :hints and :props, ~
           but got ~x0."
          opts))
     ((ztype-entry name wrld)
      (er soft ctx "~x0 is already a type." name))
     (t
      (let ((satisfies (cadr (assoc-keyword :satisfies opts)))
            (is-set (cadr (assoc-keyword :is-set opts)))
            (u-hints (cadr (assoc-keyword :hints opts)))
            (props (cadr (assoc-keyword :props opts))))
        (mv-let (m body0)
          (texp-pred texp 'x (cons name pred) t wrld)
          (if m
              (er soft ctx "~@0" m)
            (let* ((set0 (texp-set texp (cons name pred) wrld))
                   (sub (ztype-name name "$SUB"))
                   (set-term (and set0 (if satisfies (list sub) set0)))
                   (body (if satisfies `(and ,body0 ,satisfies) body0))
                   (lemma (ztype-name name "$WITNESS-IN"))
                   (auto (and is-set (null u-hints) set-term))
                   (hints (or u-hints
                              (and auto
                                   `(("Goal" :in-theory (e/d (,lemma) (,pred)))
                                     (witness ,set-term)))))
                   (wterms (witness-terms hints)))
              (cond
               ((and is-set (null hints))
                (er soft ctx
                    "~x0 is declared :is-set t, but its proof obligation, ~
                     (exists s (forall x (equal (in x s) (~x1 x)))), cannot ~
                     be proved automatically: ~x2 is not built from types that ~
                     are sets.  Give :hints for it, for example (witness S) ~
                     for a set S whose elements are those of the type."
                    name pred texp))
               (t
                (value
                 (append
                  (if (zq-has-quantifier body)
                      `((defunz ,pred (x) ,body))
                    `((defunz ,pred (x)
                        (declare (xargs :guard t :verify-guards nil))
                        ,body)
                      (make-event
                       '(:or (verify-guards ,pred)
                             (value-triple :guards-not-verified)))))
                  (and auto satisfies
                       `((defunz ,sub () (zsub x ,set0 ,satisfies) :gen-in t)
                         (in-theory (disable ,sub (:e ,sub)))))
                  ;; The automatic proof: the membership of the set that texp
                  ;; denotes, then the obligation by witness.
                  (and auto
                       `((with-props-of
                          (,set-term) nil
                          (defthmdz ,lemma
                            (equal (in x ,set-term) (,pred x))
                            :hints (,@(and (not (quant-form-p body))
                                           `(("Goal" :in-theory
                                              (enable ,pred))))
                                    ,@(and (zq-has-quantifier body)
                                           '((quant-rewrite))))))))
                  (and is-set (is-set-events name pred hints props wterms))
                  (list (table-event name pred (and is-set t) props wterms))
                  `((value-triple ',name))))))))))))))

(defmacro deftypez (name texp &rest opts)
  `(make-event
    (er-let* ((evs (deftypez-fn ',name ',texp ',opts 'deftypez state)))
      (value (cons 'progn evs)))))

(defun register-typez-fn (name opts ctx state)
  (declare (xargs :mode :program :stobjs state))
  (let* ((wrld (w state))
         (pred (cadr (assoc-keyword :predicate opts)))
         (is-set (cadr (assoc-keyword :is-set opts)))
         (hints (cadr (assoc-keyword :hints opts)))
         (props (cadr (assoc-keyword :props opts))))
    (cond
     ((not (and (keyword-value-listp opts)
                (subsetp-eq (evens opts) '(:predicate :is-set :hints :props))))
      (er soft ctx
          "The options of register-typez are :predicate, :is-set, :hints and ~
           :props, but got ~x0."
          opts))
     ((not (and (symbolp name) name))
      (er soft ctx "Bad type name: ~x0." name))
     ((not (and (symbolp pred) (function-symbolp pred wrld)
                (equal (len (formals pred wrld)) 1)))
      (er soft ctx "The :predicate of ~x0 must be a function of one argument."
          name))
     ((ztype-entry name wrld)
      (er soft ctx "~x0 is already a type." name))
     ((and is-set (null hints))
      (er soft ctx
          "Register-typez ~x0 :is-set t needs :hints for its proof obligation, ~
           for example (witness S)."
          name))
     (t
      (let ((wterms (witness-terms hints)))
        (value
         (append (and is-set (is-set-events name pred hints props wterms))
                 (list (table-event name pred (and is-set t) props wterms))
                 `((value-triple ',name)))))))))

(defmacro register-typez (name &rest opts)
  `(make-event
    (er-let* ((evs (register-typez-fn ',name ',opts 'register-typez state)))
      (value (cons 'progn evs)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
;;; Subtypes and disjointness, as defdata-subtype and defdata-disjoint
;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defun subtype-event (t1 t2 kind hints wrld)
  (declare (xargs :mode :program))
  (let ((m (or (type-check t1 wrld) (type-check t2 wrld))))
    (if m
        (mv m nil)
      (let ((p1 (type-call t1 'x wrld))
            (p2 (type-call t2 'x wrld)))
        (mv nil
            `(defthmz ,(packn-pos (list t1 (if (eq kind :subtype)
                                               '-is-subtype-of-
                                             '-is-disjoint-with-)
                                        t2)
                                  t1)
               (implies ,p1 ,(if (eq kind :subtype) p2 `(not ,p2)))
               ,@(and hints `(:hints ,hints))
               :rule-classes :forward-chaining))))))

(defmacro deftypez-subtype (t1 t2 &key hints)
  `(make-event
    (mv-let (m ev)
      (subtype-event ',t1 ',t2 :subtype ',hints (w state))
      (if m (er soft 'deftypez-subtype "~@0" m) (value ev)))))

(defmacro deftypez-disjoint (t1 t2 &key hints)
  `(make-event
    (mv-let (m ev)
      (subtype-event ',t1 ',t2 :disjoint ',hints (w state))
      (if m (er soft 'deftypez-disjoint "~@0" m) (value ev)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
;;; Definez, as definec
;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defun keyword-type-to-name (k)

; :nat -> nat, in ZF, as definec interns type keywords in the current
; package.

  (declare (xargs :mode :program))
  (if (keywordp k)
      (intern$ (symbol-name k) "ZF")
    k))

(defun type-items (rest)

; The leading types of rest (keywords).

  (declare (xargs :mode :program))
  (if (and (consp rest) (keywordp (car rest)))
      (cons (keyword-type-to-name (car rest)) (type-items (cdr rest)))
    nil))

(defun parse-typed-args (args)

; (mv msg tfs): args is (x1 :T ... :T x2 :T ...); tfs is ((x1 T ...) ...).

  (declare (xargs :mode :program))
  (cond
   ((endp args) (mv nil nil))
   ((not (and (symbolp (car args)) (car args) (not (keywordp (car args)))))
    (mv (msg "Expected an argument name, but got ~x0 (types are keywords such ~
              as :nat)."
             (car args))
        nil))
   (t
    (let ((types (type-items (cdr args))))
      (if (null types)
          (mv (msg "The argument ~x0 has no type (a keyword such as :nat)."
                   (car args))
              nil)
        (mv-let (m more)
          (parse-typed-args (nthcdr (1+ (len types)) args))
          (mv m (cons (cons (car args) types) more))))))))

(defun types-check (types wrld)
  (declare (xargs :mode :program))
  (and (consp types)
       (or (type-check (car types) wrld)
           (types-check (cdr types) wrld))))

(defun tfs-check (tfs wrld)
  (declare (xargs :mode :program))
  (and (consp tfs)
       (or (types-check (cdr (car tfs)) wrld)
           (tfs-check (cdr tfs) wrld))))

(defun type-calls-for (v types wrld)
  (declare (xargs :mode :program))
  (cond ((endp types) nil)
        ((eq (car types) 'all) (type-calls-for v (cdr types) wrld))
        (t (cons (type-call (car types) v wrld)
                 (type-calls-for v (cdr types) wrld)))))

(defun tfs-ic (tfs wrld)

; The conjuncts of the input contract; all is dropped, as in definec.

  (declare (xargs :mode :program))
  (if (endp tfs)
      nil
    (append (type-calls-for (car (car tfs)) (cdr (car tfs)) wrld)
            (tfs-ic (cdr tfs) wrld))))

(defun all-guard-verified-p (terms wrld)
  (declare (xargs :mode :program))
  (or (endp terms)
      (and (eq (acl2::symbol-class (car (car terms)) wrld)
               :common-lisp-compliant)
           (all-guard-verified-p (cdr terms) wrld))))

(defun definez-fn (name args ret rest ctx state)
  (declare (xargs :mode :program :stobjs state))
  (let ((wrld (w state)))
    (mv-let (m0 tfs)
      (parse-typed-args args)
      (mv-let (dcls body opts)
        (zq-split-defunz rest)
        (let* ((ret (keyword-type-to-name ret))
               (vars (strip-cars tfs))
               (fch (cadr (assoc-keyword :function-contract-hints opts)))
               (skip-fc (cadr (assoc-keyword :skip-function-contractp opts)))
               (bch (cadr (assoc-keyword :body-contracts-hints opts)))
               (opts (zq-remove-keywords '(:function-contract-hints
                                           :skip-function-contractp
                                           :body-contracts-hints)
                                         opts))
               (m (or m0
                      (and (not (keywordp ret))
                           (not (symbolp ret))
                           (msg "The result type must be a keyword such as ~
                                 :nat, but got ~x0."
                                ret))
                      (and (not (keyword-value-listp opts))
                           (msg "After the body, only keyword options: ~x0."
                                opts))
                      (tfs-check tfs wrld)
                      (type-check ret wrld))))
          (if m
              (er soft ctx "~@0" m)
            (let* ((ic-list (tfs-ic tfs wrld))
                   (ic (cond ((null ic-list) t)
                             ((null (cdr ic-list)) (car ic-list))
                             (t `(and ,@ic-list))))
                   (oc (if (eq ret 'all)
                           t
                         (type-call ret (cons name vars) wrld)))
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
                           (:types . ,(strip-cdrs tfs))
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

; (zdomain fn wrld) returns (mv msg info).  If msg is nil, info is an alist:
;
;   :dom    the domain set: for one argument of type T, (T$type); for
;           several, the set of their argument lists, as in zify*:
;           (cartesian (T1$type) (cartesian (T2$type) ... (singleton nil)))
;   :var    a variable for an element of :dom
;   :args   the arguments of fn as terms over :var: (:var) for one argument,
;           else (car :var), (car (cdr :var)), ...
;   :props  the props of the T$type-in rules
;   :graph  (zimg var dom (cons var (fn . args)))
;   :zify   (zify fn$graph fn :dom dom) for one argument, else nil
;
; Otherwise msg says why not: an argument has a type that was not proved to be
; a set, or several types.

(defun zdomain-sets (tfs wrld)

; (mv msg sets) for the arguments in tfs, ((v T ...) ...).

  (declare (xargs :mode :program))
  (if (endp tfs)
      (mv nil nil)
    (let ((v (car (car tfs)))
          (types (cdr (car tfs))))
      (cond
       ((not (and (consp types) (null (cdr types))))
        (mv (msg "cannot zify: the argument ~x0 has several types, ~x1.  ~
                  Define their intersection with deftypez." v types)
            nil))
       ((not (type-set (car types) wrld))
        (mv (msg "cannot zify: the domain is not known to be a set.  The ~
                  argument ~x0 has type ~x1, which was not proved to be a set ~
                  (deftypez :is-set t)."
                 v (car types))
            nil))
       (t (mv-let (m sets)
            (zdomain-sets (cdr tfs) wrld)
            (mv m (cons (type-set (car types) wrld) sets))))))))

(defun arglist-set (sets)
  (declare (xargs :mode :program))
  (if (endp sets)
      '(singleton nil)
    `(cartesian ,(car sets) ,(arglist-set (cdr sets)))))

(defun nth-arg-terms (v n)
  (declare (xargs :mode :program))
  (if (zp n)
      nil
    (cons `(car ,v) (nth-arg-terms `(cdr ,v) (1- n)))))

(defun types-props (types wrld)
  (declare (xargs :mode :program))
  (if (endp types)
      nil
    (union-eq (ztype-get :props (car types) wrld)
              (types-props (cdr types) wrld))))

(defun zdomain (fn wrld)
  (declare (xargs :mode :program))
  (let ((sig (cdr (assoc-eq fn (table-alist 'zsig-table wrld)))))
    (if (null sig)
        (mv (msg "~x0 has no signature: define it with definez, giving the ~
                  type of each argument."
                 fn)
            nil)
      (let* ((vars (cdr (assoc-eq :formals sig)))
             (types (cdr (assoc-eq :types sig)))
             (tfs (pairlis$ vars types))
             (v (if (member-eq 'p vars) 'p- 'p))
             (unary (and (consp vars) (null (cdr vars)))))
        (mv-let (m sets)
          (zdomain-sets tfs wrld)
          (if m
              (mv m nil)
            (let ((dom (if unary (car sets) (arglist-set sets)))
                  (args (if unary (list v) (nth-arg-terms v (len vars)))))
              (mv nil
                  `((:dom . ,dom)
                    (:var . ,v)
                    (:args . ,args)
                    (:props . ,(types-props (strip-cadrs tfs) wrld))
                    (:graph . (zimg ,v ,dom (cons ,v (,fn ,@args))))
                    (:zify . ,(and unary
                                   `(zify ,(ztype-name fn "$GRAPH") ,fn
                                          :dom ,dom))))))))))))

(defmacro show-zdomain (fn)
  `(make-event
    (mv-let (m info)
      (zdomain ',fn (w state))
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

; With :is-set t, name$type-in must be proved: (equal (in x (name$type)) (pred
; x)) up to props, and :props must be among its props.

  (declare (xargs :mode :program))
  (and
   (symbolp key)
   (alistp val)
   (equal (strip-cars val) '(:predicate :is-set :type-fn :props))
   (let ((pred (cdr (assoc-eq :predicate val)))
         (is-set (cdr (assoc-eq :is-set val)))
         (type-fn (cdr (assoc-eq :type-fn val)))
         (props (cdr (assoc-eq :props val))))
     (and
      (symbolp pred)
      (function-symbolp pred wrld)
      (equal (len (formals pred wrld)) 1)
      (symbol-listp props)
      (if is-set
          (and (eq is-set t)
               (eq type-fn (ztype-name key "$TYPE"))
               (function-symbolp type-fn wrld)
               (thm-matches (ztype-name key "$TYPE-IN") nil
                            `(equal (in x (,type-fn)) (,pred x))
                            wrld)
               (subsetp-eq props (thm-props (ztype-name key "$TYPE-IN") wrld)))
        (and (null type-fn) (null props)))))))

(defun all-types-lists-p (types wrld)
  (declare (xargs :mode :program))
  (or (endp types)
      (and (true-listp (car types))
           (consp (car types))
           (null (types-check (car types) wrld))
           (all-types-lists-p (cdr types) wrld))))

(defun zsig-table-guard (key val wrld)

; The formals are those of the function, the types are types, and :contract,
; when not nil, is name-contract, proved: (implies IC OC).

  (declare (xargs :mode :program))
  (and
   (symbolp key)
   (alistp val)
   (equal (strip-cars val) '(:formals :types :ret :contract))
   (let* ((vars (cdr (assoc-eq :formals val)))
          (types (cdr (assoc-eq :types val)))
          (ret (cdr (assoc-eq :ret val)))
          (contract (cdr (assoc-eq :contract val))))
     (and
      (function-symbolp key wrld)
      (equal (formals key wrld) vars)
      (true-listp types)
      (equal (len types) (len vars))
      (all-types-lists-p types wrld)
      (null (type-check ret wrld))
      (if (eq ret 'all)
          (null contract)
        (let* ((ic-list (trans-list-or-fail (tfs-ic (pairlis$ vars types) wrld)
                                            wrld))
               (oc (trans-or-fail (type-call ret (cons key vars) wrld) wrld)))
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
