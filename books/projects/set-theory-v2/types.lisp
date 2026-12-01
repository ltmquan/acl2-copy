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
;   (setof e)                        sets whose elements are all of type e (ZF)
;   (relationof e1 e2)               relations from e1 to e2: (setof (cons e1 e2))
;   (functionof e1 e2)               functions from e1 into e2: relations from
;                                    e1 to e2 that are functions whose domain
;                                    contains every e1; only as the whole
;                                    expression, and e1 must be a set type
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
; enum of a constant list, powerset for setof, S itself for elementof, and
; Comprehension, a generated name$sub, for :satisfies); name$witness-in,
; (equal (in x S) (namep x)), is proved, and the obligation follows by a
; witness at S.  The props of the sets in the witness hints are added (see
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
;   - with :gen-set t, the graph f$graph, by zify (one argument) or zify*
;     (several), on the domain built from the name$type sets of the argument
;     types, with :ran (R$type) when the result type R is a set (:ran-hints
;     for its obligation); it is an error if an argument type was not proved
;     to be a set.  (zdomain f wrld) computes the zify event.
;
; The tables ztype-table and zsig-table have guards that check their entries
; against the events that justify them.

(include-book "acl2")

; Sets.lisp has in-singleton, singleton-not-0 and in-insert and disables
; singleton and insert; base.lisp disables the executable counterparts of
; singleton, union2 and insert, and defunz those of functions with constrained
; ancestors (such as name$sub below).  So (singleton nil), which ends sets of
; argument lists, is reasoned about by in-singleton.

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

(defun zt-trans-or-fail (x wrld)
  (declare (xargs :mode :program))
  (mv-let (erp val)
    (acl2::translate-cmp x t t t 'ztype wrld (acl2::default-state-vars nil))
    (if erp :fail val)))

(defun zt-trans-list-or-fail (xs wrld)
  (declare (xargs :mode :program))
  (if (endp xs)
      nil
    (let ((a (zt-trans-or-fail (car xs) wrld))
          (r (zt-trans-list-or-fail (cdr xs) wrld)))
      (if (or (eq a :fail) (eq r :fail)) :fail (cons a r)))))

; Props.  Defthmz adds the props of the functions in a theorem's formula
; (zq-theorem-props).  A proof by a witness also needs the props of the
; witness (for example a cartesian needs the props of its images), which the
; formula need not mention.  With-props-of adds the props of the given terms,
; and the extra props, to a defthmz event, or to the :props of a table entry.

(defun zt-props-of-terms (terms wrld)
  (declare (xargs :mode :program))
  (if (or (atom terms) (eq terms :fail))
      nil
    (union-eq (zq-theorem-props (car terms) wrld)
              (zt-props-of-terms (cdr terms) wrld))))

(defun zt-witness-args (ws)
  (declare (xargs :mode :program))
  (cond ((atom ws) nil)
        ((and (consp (car ws)) (eq (car (car ws)) :tuple))
         (append (cdr (car ws)) (zt-witness-args (cdr ws))))
        (t (cons (car ws) (zt-witness-args (cdr ws))))))

(defun zt-witness-list-args (ws wrld)

; The terms in the list of witnesses of (witness name ws): terms, or lists of
; terms.

  (declare (xargs :mode :program))
  (cond ((atom ws) nil)
        ((and (consp (car ws))
              (or (consp (car (car ws)))
                  (not (and (symbolp (car (car ws)))
                            (or (acl2::function-symbolp (car (car ws)) wrld)
                                (getpropc (car (car ws)) 'acl2::macro-args
                                          nil wrld)
                                (eq (car (car ws)) 'quote))))))
         (append (car ws) (zt-witness-list-args (cdr ws) wrld)))
        (t (cons (car ws) (zt-witness-list-args (cdr ws) wrld)))))

(defun zt-witness-terms (hints wrld)

; The terms in (witness name ws) and (zq-witness-all ...) hints.

  (declare (xargs :mode :program))
  (cond ((atom hints) nil)
        ((and (consp (car hints)) (eq (car (car hints)) 'witness))
         (append (zt-witness-list-args
                  (zq-witness-terms-list (caddr (car hints)) wrld)
                  wrld)
                 (zt-witness-terms (cdr hints) wrld)))
        ((and (consp (car hints)) (eq (car (car hints)) 'zq-witness-all))
         (append (zt-witness-args (cdr (car hints)))
                 (zt-witness-terms (cdr hints) wrld)))
        (t (zt-witness-terms (cdr hints) wrld))))

(defun zt-props (terms extra wrld)

; The props of the (untranslated) terms and the extra props, without zfc.

  (declare (xargs :mode :program))
  (remove-eq 'zfc
             (union-eq extra
                       (zt-props-of-terms (zt-trans-list-or-fail terms wrld) wrld))))

(defmacro defthmz-with-props (terms extra kind name formula &rest args)

; (kind name formula ,@args :props props), kind being defthmz or defthmdz,
; with the props of terms and extra.

  `(zq-make-event
    (value (list* ',kind ',name ',formula
                  (append ',args
                          (list :props
                                (cons 'zfc
                                      (zt-props ',terms ',extra
                                                (w state)))))))))

(defmacro ztype-table-with-props (terms extra name alist)

; (table ztype-table 'name '(,@alist (:props . props))).

  `(zq-make-event
    (value (list 'table 'ztype-table '',name
                 (list 'quote
                       (append ',alist
                               (list (cons :props
                                           (zt-props ',terms ',extra
                                                     (w state))))))))))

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

(defun zt-type-check (name wrld)

; Nil if name is a type, else a message.

  (declare (xargs :mode :program))
  (if (and (symbolp name) (ztype-entry name wrld))
      nil
    (msg "~x0 is not a type (see deftypez and register-typez)." name)))

(defun zt-type-call (name v wrld)
  (declare (xargs :mode :program))
  (list (ztype-get :predicate name wrld) v))

(defun zt-type-set (name wrld)

; The set of the type, or nil.

  (declare (xargs :mode :program))
  (let ((fn (ztype-get :type-fn name wrld)))
    (and fn (list fn))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
;;; Type expressions
;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defun zt-texp-constant-p (e)
  (declare (xargs :mode :program))
  (or (and (consp e) (eq (car e) 'quote))
      (acl2-numberp e) (stringp e) (characterp e)
      (eq e t) (eq e nil) (keywordp e)))

(defun zt-occurs (x tree)
  (declare (xargs :mode :program))
  (cond ((eq x tree) t)
        ((atom tree) nil)
        (t (or (zt-occurs x (car tree)) (zt-occurs x (cdr tree))))))

(defun zt-fresh-var (v n)

; The first of y, y1, y2, ... that does not occur in the term v, as the bound
; variable of a quantifier over the elements of v.

  (declare (xargs :mode :program))
  (let ((y (if (zp n) 'y (packn (list 'y n)))))
    (if (zt-occurs y v)
        (zt-fresh-var v (1+ n))
      y)))

(mutual-recursion

(defun texp-pred (e v self top wrld)

; (mv msg term): the predicate of type expression e at the term v.  Self is
; (name . predicate) for the type being defined; top is t at the top of the
; expression (where listof is allowed).

  (declare (xargs :mode :program))
  (cond
   ((zt-texp-constant-p e) (mv nil `(equal ,v ,e)))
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
    (let ((ts (zt-trans-or-fail (cadr e) wrld)))
      (if (or (eq ts :fail) (acl2::all-vars ts))
          (mv (msg "In ~x0, the set must be a term without variables." e)
              nil)
        (mv nil `(in ,v ,(cadr e))))))
   ((and (consp e) (eq (car e) 'relationof) (= (len e) 3))
    (texp-pred `(setof (cons ,(cadr e) ,(caddr e))) v self top wrld))
   ((and (consp e) (eq (car e) 'functionof))
    (mv (msg "Functionof is allowed only as the whole type expression of a ~
              deftypez, but ~x0 is not." e)
        nil))
   ((and (consp e) (eq (car e) 'setof) (= (len e) 2))
    (let ((y (zt-fresh-var v 0)))
      (mv-let (m t1)
        (texp-pred (cadr e) y self nil wrld)
        (mv m `(forall ,y (implies (in ,y ,v) ,t1))))))
   ((and (symbolp e) (null (zt-type-check e wrld)))
    (mv nil (zt-type-call e v wrld)))
   ((symbolp e) (mv (zt-type-check e wrld) nil))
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

(defun zt-enum-set (vals)
  (declare (xargs :mode :program))
  (cond ((endp vals) 0)
        ((endp (cdr vals)) `(singleton ',(car vals)))
        (t `(insert ',(car vals) ,(zt-enum-set (cdr vals))))))

(defun zt-union2-all (terms)
  (declare (xargs :mode :program))
  (cond ((endp terms) 0)
        ((endp (cdr terms)) (car terms))
        (t `(union2 ,(car terms) ,(zt-union2-all (cdr terms))))))

(mutual-recursion

(defun texp-set (e self wrld)

; A set term whose elements are those of type expression e, or nil if none is
; known (a component not proved to be a set, recursion, enum of a list that
; is not a constant).

  (declare (xargs :mode :program))
  (cond
   ((zt-texp-constant-p e) `(singleton ,e))
   ((eq e (car self)) nil)
   ((and (consp e) (member-eq (car e) '(oneof or anyof)))
    (let ((sets (texp-set-lst (cdr e) self wrld)))
      (and (not (member-eq nil sets)) (zt-union2-all sets))))
   ((and (consp e) (eq (car e) 'cons) (= (len e) 3))
    (let ((s1 (texp-set (cadr e) self wrld))
          (s2 (texp-set (caddr e) self wrld)))
      (and s1 s2 `(cartesian ,s1 ,s2))))
   ((and (consp e) (member-eq (car e) '(enum member)) (= (len e) 2)
         (consp (cadr e)) (eq (car (cadr e)) 'quote)
         (true-listp (cadr (cadr e))))
    (zt-enum-set (cadr (cadr e))))
   ((and (consp e) (eq (car e) 'elementof) (= (len e) 2))
    (cadr e))
   ((and (consp e) (eq (car e) 'relationof) (= (len e) 3))
    (texp-set `(setof (cons ,(cadr e) ,(caddr e))) self wrld))
   ((and (consp e) (eq (car e) 'setof) (= (len e) 2))
    (let ((s1 (texp-set (cadr e) self wrld)))
      (and s1 `(powerset ,s1))))
   ((and (symbolp e) (null (zt-type-check e wrld)))
    (zt-type-set e wrld))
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

(defun zt-is-set-events (name pred hints props wterms)
  (declare (xargs :mode :program))
  (let ((is-set (ztype-name name "$IS-SET"))
        (holds (ztype-name name "$IS-SET-HOLDS"))
        (type-fn (ztype-name name "$TYPE"))
        (type-in (ztype-name name "$TYPE-IN")))
    `((defunz ,is-set ()
        (exists s (forall x (equal (in x s) (,pred x))))
        :skolem-name ,type-fn)
      (defthmz-with-props
       ,wterms ,props defthmz ,holds
       (,is-set)
       :hints (,@hints (zq-skolemize-all)))
      (defthmz-with-props
       ,wterms ,props defthmz ,type-in
       (equal (in x (,type-fn)) (,pred x))
       :hints (("Goal" :use ,holds
                :in-theory (e/d (,is-set) (,pred ,holds)))
               (zq-witness-all x)))

; Theorems about (name$type) need the props of name$type-in, which come from
; the set that witnessed name$is-set and so are not among the ancestors of
; name$type.  Recording them lets defthmz and zify find them.

      (zq-make-event
       (value `(table zq-fn-props-table ',',type-fn
               ',(zt-thm-props ',type-in (w state))))))))

(defun zt-table-event (name pred is-set props wterms)
  (declare (xargs :mode :program))
  `(ztype-table-with-props
    ,(and is-set wterms) ,(and is-set props) ,name
    ((:predicate . ,pred)
     (:is-set . ,is-set)
     (:type-fn . ,(and is-set (ztype-name name "$TYPE"))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
;;; Deftypez and register-typez
;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defun zt-texp-recursive-p (e name)

; Whether e is recursive (mentions name or has listof).

  (declare (xargs :mode :program))
  (cond ((eq e name) t)
        ((atom e) nil)
        ((eq (car e) 'quote) nil)
        ((eq (car e) 'listof) t)
        (t (or (zt-texp-recursive-p (car e) name)
               (zt-texp-recursive-p (cdr e) name)))))

(defun zt-pred-events (pred body)

; The predicate, by defunz; without quantifiers it has guard t, verified if
; possible (quietly).

  (declare (xargs :mode :program))
  (if (zq-has-quantifier body)
      `((defunz ,pred (x) ,body))
    `((defunz ,pred (x)
        (declare (xargs :guard t :verify-guards nil))
        ,body)
      (with-output :off :all
        (make-event
         '(:or (verify-guards ,pred)
               (value-triple :guards-not-verified)))))))

(mutual-recursion

(defun zt-setof-bridges (e self wrld)

; For each (setof e1) in e with a set s1, innermost first, the pair (s1 p1),
; p1 the predicate of e1 at y.  The automatic is-set proof first proves (equal (subset z s1)
; (forall y (implies (in y z) p1))), an equality of two quantifiers, for each.

  (declare (xargs :mode :program))
  (cond
   ((atom e) nil)
   ((eq (car e) 'quote) nil)
   ((and (eq (car e) 'relationof) (= (len e) 3))
    (zt-setof-bridges `(setof (cons ,(cadr e) ,(caddr e))) self wrld))
   ((and (eq (car e) 'setof) (= (len e) 2))
    (let ((s1 (texp-set (cadr e) self wrld)))
      (mv-let (m p1)
        (texp-pred (cadr e) 'y self nil wrld)
        (append (zt-setof-bridges (cadr e) self wrld)
                (and s1 (not m) (list (list s1 p1)))))))
   ((member-eq (car e) '(cons oneof or anyof))
    (zt-setof-bridges-lst (cdr e) self wrld))
   (t nil)))

(defun zt-setof-bridges-lst (es self wrld)
  (declare (xargs :mode :program))
  (if (endp es)
      nil
    (append (zt-setof-bridges (car es) self wrld)
            (zt-setof-bridges-lst (cdr es) self wrld))))
)

(defun zt-bridge-events (name pairs k)
  (declare (xargs :mode :program))
  (if (endp pairs)
      nil
    (cons `(local (defthmz ,(ztype-name name
                                        (concatenate 'string "$BRIDGE-"
                                                     (coerce (explode-atom k
                                                                           10)
                                                             'string)))
                    (equal (subset z ,(car (car pairs)))
                           (forall y (implies (in y z) ,(cadr (car pairs)))))
                    :hints ((quant-rewrite))))
          (zt-bridge-events name (cdr pairs) (1+ k)))))

(defun zt-functionof (texp satisfies self wrld)

; (mv msg texp satisfies).  (functionof e1 e2) is (relationof e1 e2) with
; :satisfies conjoining that x is a function whose domain contains every
; object of type e1, so a function from e1 into e2.

  (declare (xargs :mode :program))
  (if (and (consp texp) (eq (car texp) 'functionof))
      (cond
       ((not (= (len texp) 3))
        (mv (msg "Functionof takes two type expressions, but got ~x0."
                 texp)
            nil nil))
       ((not (texp-set (cadr texp) self wrld))
        (mv (msg "In ~x0, the domain ~x1 is not known to be a set (deftypez ~
                  or register-typez :is-set t).  A function's domain is a set, ~
                  so no function contains every object of a proper class in ~
                  its domain."
                 texp (cadr texp))
            nil nil))
       (t
        (mv-let (m p1)
          (texp-pred (cadr texp) 'a self nil wrld)
          (if m
              (mv m nil nil)
            (let ((fn-cond `(and (funp x)
                                 (forall a (implies ,p1 (in a (dom x)))))))
              (mv nil
                  `(relationof ,(cadr texp) ,(caddr texp))
                  (if satisfies `(and ,fn-cond ,satisfies) fn-cond)))))))
    (mv nil texp satisfies)))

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
      (mv-let (m-fn texp satisfies)
        (zt-functionof texp (cadr (assoc-keyword :satisfies opts))
                       (cons name pred) wrld)
      (if m-fn
          (er soft ctx "~@0" m-fn)
      (let ((is-set (cadr (assoc-keyword :is-set opts)))
            (u-hints (cadr (assoc-keyword :hints opts)))
            (props (cadr (assoc-keyword :props opts))))
        (let* ((core (if (and satisfies (zt-texp-recursive-p texp name))
                         (ztype-name name "$COREP")
                       pred)))
        (mv-let (m body0)
          (texp-pred texp 'x (cons name core) t wrld)
          (if m
              (er soft ctx "~@0" m)
            (let* ((set0 (texp-set texp (cons name pred) wrld))
                   (sub (ztype-name name "$SUB"))
                   (set-term (and set0 (if satisfies (list sub) set0)))
                   (body (cond ((not satisfies) body0)
                               ((eq core pred) `(and ,body0 ,satisfies))
                               (t `(and (,core x) ,satisfies))))
                   (lemma (ztype-name name "$WITNESS-IN"))
                   (auto (and is-set (null u-hints) set-term))
                   (hints (or u-hints
                              (and auto
                                   `(("Goal" :in-theory
                                      (e/d (,lemma) (,pred)))
                                     (zq-witness-all ,set-term)))))
                   (wterms (zt-witness-terms hints wrld)))
              (cond
               ((and is-set (null hints))
                (er soft ctx
                    "~x0 is declared :is-set t, but its proof obligation, ~
                     (exists s (forall x (equal (in x s) (~x1 x)))), cannot ~
                     be proved automatically: ~x2 is not built from types that ~
                     are sets.  Give :hints for it, for example a witness ~
                     hint at a set S whose elements are those of the type."
                    name pred texp))
               (t
                (value
                 (append
                  (and (not (eq core pred))
                       (zt-pred-events core body0))
                  (zt-pred-events pred body)
                  (and auto satisfies
                       `((defunz ,sub () (zsub x ,set0 ,satisfies))
                         (in-theory (disable ,sub))))
                  ;; The automatic proof: the membership of the set that texp
                  ;; denotes, then the obligation by witness.
                  (and auto
                       `((encapsulate
                           ()
                           ,@(zt-bridge-events
                              name (zt-setof-bridges texp (cons name pred)
                                                     wrld)
                              1)
                           (defthmz-with-props
                            (,set-term) nil defthmdz ,lemma
                            (equal (in x ,set-term) (,pred x))
                            :hints (("Goal" :in-theory
                                     (enable ,@(and (not (quant-form-p body))
                                                    (list pred))
                                             ,@(and satisfies (list sub))))
                                    ,@(and (zq-has-quantifier body)
                                           '((quant-rewrite))))))))
                  (and is-set (zt-is-set-events name pred hints props wterms))
                  (list (zt-table-event name pred (and is-set t) props wterms))
                  `((value-triple ',name)))))))))))))))))

(defmacro deftypez (name texp &rest opts)
  `(zq-quiet (deftypez-fn ',name ',texp ',opts 'deftypez state)))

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
           for example a witness hint at a set S."
          name))
     (t
      (let ((wterms (zt-witness-terms hints wrld)))
        (value
         (append (and is-set (zt-is-set-events name pred hints props wterms))
                 (list (zt-table-event name pred (and is-set t) props wterms))
                 `((value-triple ',name)))))))))

(defmacro register-typez (name &rest opts)
  `(zq-quiet (register-typez-fn ',name ',opts 'register-typez state)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
;;; Subtypes and disjointness, as defdata-subtype and defdata-disjoint
;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defun zt-subtype-event (t1 t2 kind hints wrld)
  (declare (xargs :mode :program))
  (let ((m (or (zt-type-check t1 wrld) (zt-type-check t2 wrld))))
    (if m
        (mv m nil)
      (let ((p1 (zt-type-call t1 'x wrld))
            (p2 (zt-type-call t2 'x wrld)))
        (mv nil
            `(defthmz ,(packn-pos (list t1 (if (eq kind :subtype)
                                               '-is-subtype-of-
                                             '-is-disjoint-with-)
                                        t2)
                                  t1)
               (implies ,p1 ,(if (eq kind :subtype) p2 `(not ,p2)))
               ,@(and hints `(:hints ,hints))
               :rule-classes ,(if (eq t2 'all) nil :forward-chaining)))))))

(defmacro deftypez-subtype (t1 t2 &key hints)
  `(zq-make-event
    (mv-let (m ev)
      (zt-subtype-event ',t1 ',t2 :subtype ',hints (w state))
      (if m (er soft 'deftypez-subtype "~@0" m) (value ev)))))

(defmacro deftypez-disjoint (t1 t2 &key hints)
  `(zq-make-event
    (mv-let (m ev)
      (zt-subtype-event ',t1 ',t2 :disjoint ',hints (w state))
      (if m (er soft 'deftypez-disjoint "~@0" m) (value ev)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
;;; Definez, as definec
;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defun zt-keyword-type-to-name (k pkg)

; :nat -> nat, in the current package pkg, as definec interns type keywords.

  (declare (xargs :mode :program))
  (if (keywordp k)
      (acl2::intern-in-package-of-symbol (symbol-name k) (pkg-witness pkg))
    k))

(defun zt-type-items (rest pkg)

; The leading types of rest (keywords).

  (declare (xargs :mode :program))
  (if (and (consp rest) (keywordp (car rest)))
      (cons (zt-keyword-type-to-name (car rest) pkg) (zt-type-items (cdr rest) pkg))
    nil))

(defun zt-parse-typed-args (args pkg)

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
    (let ((types (zt-type-items (cdr args) pkg)))
      (if (null types)
          (mv (msg "The argument ~x0 has no type (a keyword such as :nat)."
                   (car args))
              nil)
        (mv-let (m more)
          (zt-parse-typed-args (nthcdr (1+ (len types)) args) pkg)
          (mv m (cons (cons (car args) types) more))))))))

(defun zt-types-check (types wrld)
  (declare (xargs :mode :program))
  (and (consp types)
       (or (zt-type-check (car types) wrld)
           (zt-types-check (cdr types) wrld))))

(defun zt-tfs-check (tfs wrld)
  (declare (xargs :mode :program))
  (and (consp tfs)
       (or (zt-types-check (cdr (car tfs)) wrld)
           (zt-tfs-check (cdr tfs) wrld))))

(defun zt-type-calls-for (v types wrld)
  (declare (xargs :mode :program))
  (cond ((endp types) nil)
        ((eq (car types) 'all) (zt-type-calls-for v (cdr types) wrld))
        (t (cons (zt-type-call (car types) v wrld)
                 (zt-type-calls-for v (cdr types) wrld)))))

(defun zt-tfs-ic (tfs wrld)

; The zt-conjuncts of the input contract; all is dropped, as in definec.

  (declare (xargs :mode :program))
  (if (endp tfs)
      nil
    (append (zt-type-calls-for (car (car tfs)) (cdr (car tfs)) wrld)
            (zt-tfs-ic (cdr tfs) wrld))))

(defun zt-all-guard-verified-p (terms wrld)
  (declare (xargs :mode :program))
  (or (endp terms)
      (and (eq (acl2::symbol-class (car (car terms)) wrld)
               :common-lisp-compliant)
           (zt-all-guard-verified-p (cdr terms) wrld))))

(defun definez-fn (name args ret rest ctx state)
  (declare (xargs :mode :program :stobjs state))
  (let ((wrld (w state)))
    (mv-let (m0 tfs)
      (zt-parse-typed-args args (current-package state))
      (mv-let (dcls body opts)
        (zq-split-defunz rest)
        (let* ((ret (zt-keyword-type-to-name ret (current-package state)))
               (vars (strip-cars tfs))
               (fch (cadr (assoc-keyword :function-contract-hints opts)))
               (skip-fc (cadr (assoc-keyword :skip-function-contractp opts)))
               (bch (cadr (assoc-keyword :body-contracts-hints opts)))
               (skip-bc (cadr (assoc-keyword :skip-body-contractsp opts)))
               (gen-set (cadr (assoc-keyword :gen-set opts)))
               (ran-hints (cadr (assoc-keyword :ran-hints opts)))
               (opts (zq-remove-keywords '(:function-contract-hints
                                           :skip-function-contractp
                                           :body-contracts-hints
                                           :skip-body-contractsp
                                           :gen-set :ran-hints)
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
                      (zt-tfs-check tfs wrld)
                      (zt-type-check ret wrld))))
          (if m
              (er soft ctx "~@0" m)
            (let* ((ic-list (zt-tfs-ic tfs wrld))
                   (ic (cond ((null ic-list) t)
                             ((null (cdr ic-list)) (car ic-list))
                             (t `(and ,@ic-list))))
                   (oc (if (eq ret 'all)
                           t
                         (zt-type-call ret (cons name vars) wrld)))
                   (guard-p (and ic-list (zt-all-guard-verified-p ic-list wrld)))
                   (contract (packn-pos (list name '-contract) name)))
              (value
               (append
                `((defunz ,name ,vars
                    ,@(and guard-p
                           `((declare (xargs :guard ,ic :verify-guards nil))))
                    ,@dcls ,body ,@opts :show-theorems nil))
                ;; Body contracts, as definec: the guards must be verified
                ;; unless :skip-body-contractsp.
                (and guard-p
                     (if skip-bc
                         '((value-triple :body-contracts-skipped))
                       `((verify-guards ,name
                           ,@(and bch `(:hints ,bch))))))
                (cond
                 ((eq oc t) '((value-triple :trivial-contract-thm)))
                 (skip-fc '((value-triple :function-contract-skipped)))
                 (t `((definez-contract ,name ,vars ,contract
                        ,(if (eq ic t) oc `(implies ,ic ,oc))
                        ,fch))))
                ;; A skipped contract is not recorded, so the table never
                ;; vouches for an unproved theorem.
                `((table zsig-table ',name
                         '((:formals . ,vars)
                           (:types . ,(strip-cdrs tfs))
                           (:ret . ,ret)
                           (:contract . ,(and (not (eq oc t)) (not skip-fc)
                                              contract)))))
                `((zq-show-theorems
                   ,name ,(append (zq-generated-theorem-names name opts)
                                  (list contract))))
                (and gen-set `((definez-gen-set ,name ,ran-hints)))
                `((value-triple ',name)))))))))))

(defmacro definez-contract (name vars contract formula hints)

; The function contract, as definec's: with the given hints, or else by
; induction on name when it is recursive (known once it is defined), with
; definec's rule classes.

  `(zq-make-event
    (value
     (list 'defthmz ',contract ',formula
           :hints (append
                   (or ',hints
                       (and (getpropc ',name 'acl2::recursivep nil (w state))
                            '(("Goal" :induct (,name ,@vars)))))
                   '((zq-skolemize-all)))
           :rule-classes '((:rewrite :backchain-limit-lst 3)
                           (:forward-chaining
                            :trigger-terms ((,name ,@vars))))))))

(defmacro definez (name args ret &rest rest)
  `(zq-quiet (definez-fn ',name ',args ',ret ',rest 'definez state)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
;;; :gen-set: the graph of a typed function, by zify
;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; (zdomain fn wrld) returns (mv msg info).  If msg is nil, info is an alist:
;
;   :dom    the domain set: for one argument of type T, (T$type); for k > 1
;           arguments, the set of their argument lists, (prodn (T1$type) ...
;           (Tk$type)), as zify* expects
;   :ran    (R$type) when the result type R is a set, else nil
;   :props  the props of the T$type-in (and R$type-in) rules
;   :zify   the event that :gen-set submits:
;             (zify fn$graph fn :dom dom [:ran ran] :props props)
;             (zify* fn$graph fn k :dom dom [:ran ran] :props props)
;
; Otherwise msg says why not: an argument has a type that was not proved to be
; a set, or several types.

(defun zt-zdomain-sets (tfs wrld)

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
       ((not (zt-type-set (car types) wrld))
        (mv (msg "cannot zify: the domain is not known to be a set.  The ~
                  argument ~x0 has type ~x1, which was not proved to be a set ~
                  (deftypez :is-set t)."
                 v (car types))
            nil))
       (t (mv-let (m sets)
            (zt-zdomain-sets (cdr tfs) wrld)
            (mv m (cons (zt-type-set (car types) wrld) sets))))))))

(defun zt-types-props (types wrld)
  (declare (xargs :mode :program))
  (if (endp types)
      nil
    (union-eq (ztype-get :props (car types) wrld)
              (zt-types-props (cdr types) wrld))))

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
             (ret (cdr (assoc-eq :ret sig)))
             (tfs (pairlis$ vars types))
             (k (len vars)))
        (mv-let (m sets)
          (zt-zdomain-sets tfs wrld)
          (cond
           (m (mv m nil))
           ((zp k)
            (mv (msg "cannot zify: ~x0 has no arguments." fn) nil))
           (t
            (let* ((dom (if (= k 1) (car sets) `(prodn ,@sets)))
                   (ran (zt-type-set ret wrld))
                   (props (zt-types-props (if ran
                                              (cons ret (strip-cadrs tfs))
                                            (strip-cadrs tfs))
                                          wrld))
                   (graph (ztype-name fn "$GRAPH"))
                   (opts `(:dom ,dom
                           ,@(and ran `(:ran ,ran))
                           ,@(and props `(:props ,props)))))
              (mv nil
                  `((:dom . ,dom)
                    (:ran . ,ran)
                    (:props . ,props)
                    (:types . ,(remove-duplicates-eq
                                (if ran
                                    (cons ret (strip-cadrs tfs))
                                  (strip-cadrs tfs))))
                    (:zify . ,(if (= k 1)
                                  `(zify ,graph ,fn ,@opts)
                                `(zify* ,graph ,fn ,k ,@opts)))))))))))))

(defmacro show-zdomain (fn)
  `(make-event
    (mv-let (m info)
      (zdomain ',fn (w state))
      (if m
          (er soft 'show-zdomain "~@0" m)
        (value `(value-triple ',info))))))

(defun zt-type-in-runes (types)
  (declare (xargs :mode :program))
  (if (endp types)
      nil
    (cons (ztype-name (car types) "$TYPE-IN")
          (zt-type-in-runes (cdr types)))))

(defun zt-gen-set-event (zify types ran-hints)

; Zify's in-name has no props (as Matt's), so its proof must not rewrite with
; the T$type-in rules, whose props it could not discharge: they are disabled
; around zify.  The ran obligation is proved by default with them enabled and
; fn disabled, so that the contract fn-contract applies; :ran-hints replace
; that default.

  (declare (xargs :mode :program))
  (let ((runes (zt-type-in-runes types))
        (fn (nth 2 zify)))
    `(encapsulate
       ()
       (local (in-theory (disable ,@runes)))
       (,@zify
        :ran-hints ,(or ran-hints
                        `(("Goal" :in-theory (e/d (,@runes) (,fn)))))))))

(defmacro definez-gen-set (fn ran-hints)

; The graph fn$graph of fn, by the zify event of zdomain; :ran-hints go to
; zify.  The ran obligation, that fn maps the domain into (R$type), follows
; from the contract fn-contract and the T$type-in rules.

  `(zq-make-event
    (mv-let (m info)
      (zdomain ',fn (w state))
      (if m
          (er soft 'definez "~@0" m)
        (value (zt-gen-set-event (cdr (assoc-eq :zify info))
                                 (cdr (assoc-eq :types info))
                                 ',ran-hints))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
;;; Table guards
;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; As zfc-table (base.lisp) and zq-table (quantifiers.lisp), each table checks
; its entries against the events that justify them.  A theorem is compared
; with its expected formula up to props: the hypotheses of the stored formula
; other than props ((p) or (force (p)) for keys p of zfc-table, which hold in
; ZF) must be the expected ones, and so must its conclusion.

(defun zt-conjuncts (term)
  (declare (xargs :mode :program))
  (case-match term
    (('if a b ''nil) (append (zt-conjuncts a) (zt-conjuncts b)))
    (& (list term))))

(defun zt-prop-call-p (h alist)
  (declare (xargs :mode :program))
  (case-match h
    (('force (p)) (and (symbolp p) (assoc-eq p alist) t))
    ((p) (and (symbolp p) (assoc-eq p alist) t))
    (& nil)))

(defun zt-remove-prop-calls (hs alist)
  (declare (xargs :mode :program))
  (cond ((endp hs) nil)
        ((zt-prop-call-p (car hs) alist) (zt-remove-prop-calls (cdr hs) alist))
        (t (cons (car hs) (zt-remove-prop-calls (cdr hs) alist)))))

(defun zt-prop-names (hs alist)
  (declare (xargs :mode :program))
  (cond ((endp hs) nil)
        ((zt-prop-call-p (car hs) alist)
         (cons (if (eq (car (car hs)) 'force) (car (cadr (car hs))) (car (car hs)))
               (zt-prop-names (cdr hs) alist)))
        (t (zt-prop-names (cdr hs) alist))))

(defun zt-thm-props (thm wrld)
  (declare (xargs :mode :program))
  (let ((f (getpropc thm 'acl2::theorem nil wrld)))
    (case-match f
      (('implies h &) (zt-prop-names (zt-conjuncts h) (table-alist 'zfc-table wrld)))
      (& nil))))

(defun zt-thm-matches (thm hyps concl wrld)
  (declare (xargs :mode :program))
  (let ((f (and (symbolp thm) (getpropc thm 'acl2::theorem nil wrld)))
        (alist (table-alist 'zfc-table wrld)))
    (and f
         (mv-let (hs c)
           (case-match f
             (('implies h c) (mv (zt-remove-prop-calls (zt-conjuncts h) alist) c))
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
               (zt-thm-matches (ztype-name key "$TYPE-IN") nil
                            `(equal (in x (,type-fn)) (,pred x))
                            wrld)
               (subsetp-eq props (zt-thm-props (ztype-name key "$TYPE-IN") wrld)))
        (and (null type-fn) (null props)))))))

(defun zt-all-types-lists-p (types wrld)
  (declare (xargs :mode :program))
  (or (endp types)
      (and (true-listp (car types))
           (consp (car types))
           (null (zt-types-check (car types) wrld))
           (zt-all-types-lists-p (cdr types) wrld))))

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
      (zt-all-types-lists-p types wrld)
      (null (zt-type-check ret wrld))
      (if (or (eq ret 'all) (null contract))
          (null contract)
        (let* ((ic-list (zt-trans-list-or-fail (zt-tfs-ic (pairlis$ vars types) wrld)
                                            wrld))
               (oc (zt-trans-or-fail (zt-type-call ret (cons key vars) wrld) wrld)))
          (and (eq contract (packn-pos (list key '-contract) key))
               (not (eq ic-list :fail))
               (not (eq oc :fail))
               (zt-thm-matches contract ic-list oc wrld))))))))

(table ztype-table nil nil
       :guard (acl2::strict-table-guard (ztype-table-guard key val world)))

(table zsig-table nil nil
       :guard (acl2::strict-table-guard (zsig-table-guard key val world)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
;;; Base types
;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; As in defdata's base: all (zt-allp), nat (natp), boolean and bool
; (booleanp), and the types of ACL2 objects below.  All is a proper class (not
; proved here), and so are atom, cons and true-list, whose members may contain
; any set.  The other ACL2 types are subsets of (acl2), so they are sets by
; Separation: name$sub is the subset of (acl2) of the type.

(defun zt-allp (x)
  (declare (xargs :guard t) (ignore x))
  t)

(register-typez all :predicate zt-allp)

(register-typez nat :predicate natp
  :is-set t
  :hints ((witness (omega))))

(register-typez boolean :predicate booleanp
  :is-set t
  :hints ((witness (pair t nil))))

(register-typez bool :predicate booleanp
  :is-set t
  :hints ((witness (pair t nil))))

(defunz integer$sub () (zsub x (acl2) (integerp x)))

(register-typez integer :predicate integerp
  :is-set t
  :hints ((witness (integer$sub))))

(defunz pos$sub () (zsub x (acl2) (posp x)))

(register-typez pos :predicate posp
  :is-set t
  :hints ((witness (pos$sub))))

(defunz rational$sub () (zsub x (acl2) (rationalp x)))

(register-typez rational :predicate rationalp
  :is-set t
  :hints ((witness (rational$sub))))

(defunz acl2-number$sub () (zsub x (acl2) (acl2-numberp x)))

(register-typez acl2-number :predicate acl2-numberp
  :is-set t
  :hints ((witness (acl2-number$sub))))

(defunz character$sub () (zsub x (acl2) (characterp x)))

(register-typez character :predicate characterp
  :is-set t
  :hints ((witness (character$sub))))

(defunz string$sub () (zsub x (acl2) (stringp x)))

(register-typez string :predicate stringp
  :is-set t
  :hints ((witness (string$sub))))

(defunz symbol$sub () (zsub x (acl2) (symbolp x)))

(register-typez symbol :predicate symbolp
  :is-set t
  :hints ((witness (symbol$sub))))

(register-typez acl2 :predicate acl2p
  :is-set t
  :hints ((witness (acl2))))

(register-typez atom :predicate atom)

(register-typez cons :predicate consp)

(register-typez true-list :predicate true-listp)

; The types of the books before this one.  None is a set.

(register-typez relation :predicate relationp)

(register-typez function :predicate funp)
