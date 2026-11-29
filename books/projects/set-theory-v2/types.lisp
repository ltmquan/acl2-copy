; License: A 3-clause BSD license.  See the LICENSE file distributed with ACL2.

(in-package "ZF")

; Experiment: types for ACL2(zfc), in the spirit of ACL2s (defdata/definec),
; fitted to sets.
;
; A type is a predicate (name x p1 ... pk), where p1 ... pk are parameters.
; It denotes the class {x : (name x p1 ... pk)}.  It is a SET (under
; hypotheses hyps over the parameters) when there is a carrier, a function
; name$carrier with
;
;   name$carrier-in:  hyps => (in x (name$carrier p1 ... pk)) = (name x p1 ... pk)
;   name$is-set:      hyps => (exists s (forall x (equal (in x s) (name x ...))))
;
; The second is the obligation "the type is a set, not merely a class", stated
; without mentioning the carrier; it is proved from the first.  A type without
; a carrier is a class not known to be a set; option :proper-class proves that
; it is not a set (the negation of name$is-set).
;
; (deftypez name (x p1 ... pk) [body] option ...)
;
;   body: a term over x and the parameters (the predicate is defined by defunz,
;     so quantifiers and set-builders may appear), or one of the type forms
;       (:in S)          elements of the set S          carrier S
;       (:enum v1 ... vn) one of the values v1 ... vn   carrier {v1, ..., vn}
;       (:prod A B)      conses of an A and a B         carrier A x B
;       (:or A B)        union                          carrier A U B
;       (:and A B)       intersection                   carrier {x in A : B}
;       (:sub A phi)     the x of type A with phi       carrier {x in A : phi}
;     where A and B are type specs: a type name, or (name a1 ... ak) for a
;     type with parameters, the ai being terms over the parameters.
;     If body is omitted, name must be an existing predicate with formals
;     (x p1 ... pk), for example natp or booleanp.
;   :set S      the carrier is S (prove: hyps => (in x S) = (name x ...))
;   :bound B    every element is in B (prove: hyps & (name x ...) => (in x B));
;               the carrier is {x in B : (name x ...)} (Comprehension)
;   :hyps hs    the type is a set only under hyps (over the parameters)
;   :is-set t   it is an error if no carrier is given or derived
;   :hints h    hints for the proof of name$carrier-in (with :set) or of
;               name$bound (with :bound)
;   :proper-class t  prove that the type is not a set:
;                 name$not-carrier: hs => (not (forall x (equal (in x s) (name x ...))))
;                 name$proper-class: hs => (not (exists s (forall x ...)))
;               the second follows from the first; for the first give
;               :proper-class-witness w, a term over s (and the parameters)
;               for an x on which s and the type disagree, and/or
;               :proper-class-hints; :proper-class-hyps hs (default none)
;
; Typed definitions:
;
; (defunt name ((v1 T1) ... (vn Tn)) [dcl ...] body
;   [:ret T] [:ret-hints h] [:guard-types t] defunz-option ...)
;
; defines name with defunz and records the signature in zsig-table.  With :ret
; it proves the contract name$ret: (implies (and (T1 v1) ...) (T (name v1 ...))).
; The types of later arguments may mention earlier arguments (dependent
; types).  With :guard-types t the input types are also the guard (only for
; executable type predicates: a predicate with a quantifier is a defun-sk,
; whose guards are not verified, so it cannot be used in a guard).
;
; The hook for :gen-set: (zdomain fn wrld) returns (mv msg info).  If the
; domain of fn is a set, msg is nil and info describes it (see zdomain);
; otherwise msg says why not, for example that an argument's type is a proper
; class.

(include-book "orders")

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
;;; Tables
;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; ztype-table: name -> alist with keys
;   :formals  (x p1 ... pk)
;   :carrier  name$carrier, or nil
;   :hyps     translated hypotheses (over p1 ... pk) under which it is a set
;   :status   :set, :class (not known to be a set) or :proper-class
;   :parent   for :sub and :and, the type spec of the supertype
;   :thm      name$carrier-in, or for a proper class name$proper-class

(table ztype-table nil nil)

; zsig-table: fn -> alist with keys :formals, :types (one spec per formal),
; :ret (a spec or nil).

(table zsig-table nil nil)

(defun ztype-entry (name wrld)
  (declare (xargs :mode :program))
  (cdr (assoc-eq name (table-alist 'ztype-table wrld))))

(defun ztype-get (key name wrld)
  (declare (xargs :mode :program))
  (cdr (assoc-eq key (ztype-entry name wrld))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
;;; Type specs
;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; A spec is a type name or (name a1 ... ak).  Spec-name and spec-args take it
; apart.

(defun spec-name (spec)
  (declare (xargs :mode :program))
  (if (consp spec) (car spec) spec))

(defun spec-args (spec)
  (declare (xargs :mode :program))
  (if (consp spec) (cdr spec) nil))

(defun spec-check (spec wrld)

; Nil if spec names a type with the right number of arguments, else a message.

  (declare (xargs :mode :program))
  (let* ((name (spec-name spec))
         (entry (and (symbolp name) (ztype-entry name wrld))))
    (cond ((not entry)
           (msg "~x0 is not a type (see deftypez)." spec))
          ((not (equal (len (spec-args spec))
                       (len (cdr (cdr (assoc-eq :formals entry))))))
           (msg "The type ~x0 has ~x1 parameter~#2~[~/s~], but ~x3 gives ~
                 ~x4."
                name
                (len (cdr (cdr (assoc-eq :formals entry))))
                (if (= (len (cdr (cdr (assoc-eq :formals entry)))) 1) 0 1)
                spec (len (spec-args spec))))
          (t nil))))

(defun spec-call (spec v)

; The predicate applied to the term v.

  (declare (xargs :mode :program))
  (list* (spec-name spec) v (spec-args spec)))

(defun spec-carrier (spec wrld)

; (mv status carrier-term hyps): status as in ztype-table; carrier-term and
; hyps (translated) are instantiated with the arguments of spec.

  (declare (xargs :mode :program))
  (let* ((name (spec-name spec))
         (params (cdr (ztype-get :formals name wrld)))
         (carrier (ztype-get :carrier name wrld))
         (alist (pairlis$ params (spec-args spec))))
    (if carrier
        (mv :set
            (cons carrier (spec-args spec))
            (acl2::sublis-var-lst alist (ztype-get :hyps name wrld)))
      (mv (ztype-get :status name wrld) nil nil))))

(defun spec-calls (tformals vs)

; The type hypotheses (spec v) for the (v spec) in tformals with v in vs (all
; of them when vs is :all).

  (declare (xargs :mode :program))
  (cond ((endp tformals) nil)
        ((or (eq vs :all) (member-eq (car (car tformals)) vs))
         (cons (spec-call (cadr (car tformals)) (car (car tformals)))
               (spec-calls (cdr tformals) vs)))
        (t (spec-calls (cdr tformals) vs))))

(defun spec-mentions (v tformals)
  (declare (xargs :mode :program))
  (and (consp tformals)
       (or (member-eq v (acl2::all-vars1-lst (spec-args (cadr (car tformals)))
                                             nil))
           (spec-mentions v (cdr tformals)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
;;; Deftypez
;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The props of a carrier: the set-builders it is built from need their props
; (for example cartesian needs the props of its images), and defthmz computes
; props only from the theorem's own formula.  So name$is-set, which does not
; mention the carrier, gets the carrier's props explicitly, and they are
; recorded in ztype-table (key :props) for zdomain.  Term must be a
; translated term (here a call of the carrier on variables).

(defmacro with-props-of (term event &optional table)
  `(make-event
    (let ((props (and ',term (zq-theorem-props ',term (w state)))))
      (value ,(if table
                  `(list 'table (nth 1 ',event) (nth 2 ',event)
                         (list 'quote
                               (append (cadr (nth 3 ',event))
                                       (list (cons :props props)))))
                `(append ',event
                         (list :props (cons 'zfc
                                            (remove-eq 'zfc props)))))))))


(defun ztype-name (name suffix)

; Name with suffix, in the package of name unless that is ACL2 or
; COMMON-LISP (for types registered from built-in predicates such as natp),
; when it is in ZF.

  (declare (xargs :mode :program))
  (if (member-equal (symbol-package-name name) '("ACL2" "COMMON-LISP"))
      (intern$ (concatenate 'string (symbol-name name) suffix) "ZF")
    (packn-pos (list name suffix) name)))

(defun conj-hyps (hyps concl)
  (declare (xargs :mode :program))
  (cond ((endp hyps) concl)
        ((endp (cdr hyps)) `(implies ,(car hyps) ,concl))
        (t `(implies (and ,@hyps) ,concl))))

(defun enum-carrier (vals)
  (declare (xargs :mode :program))
  (cond ((endp vals) 0)
        ((endp (cdr vals)) `(singleton ,(car vals)))
        ((endp (cddr vals)) `(pair ,(car vals) ,(cadr vals)))
        (t `(insert ,(car vals) ,(enum-carrier (cdr vals))))))

(defun fresh-var (v avoid)
  (declare (xargs :mode :program))
  (if (member-eq v avoid)
      (fresh-var (packn-pos (list v '-) v) avoid)
    v))

(defun deftypez-body (body x wrld)

; (mv msg pred-body kind carrier-term hyps parent enable): kind is :exact (the
; carrier is carrier-term), :bound (carrier-term is a bound) or nil.  Hyps are
; translated (from the component types).  Enable lists rules for the default
; membership proof.

  (declare (xargs :mode :program))
  (case-match body
    ((:in s)
     (mv nil `(in ,x ,s) :exact s nil nil nil))
    ((:enum . vals)
     (if (null vals)
         (mv (msg "(:enum) needs at least one value.") nil nil nil nil nil
             nil)
       (mv nil
           `(or ,@(acl2::loop$ for v in vals collect `(equal ,x ,v)))
           :exact (enum-carrier vals) nil nil '(insert singleton))))
    ((op a b)
     (if (member-eq op '(:prod :or :and))
         (let ((m (or (spec-check a wrld) (spec-check b wrld))))
           (if m
               (mv m nil nil nil nil nil nil)
             (mv-let (sa ca ha)
               (spec-carrier a wrld)
               (mv-let (sb cb hb)
                 (spec-carrier b wrld)
                 (case op
                   (:prod
                    (mv nil
                        `(and (consp ,x)
                              ,(spec-call a `(car ,x))
                              ,(spec-call b `(cdr ,x)))
                        (and (eq sa :set) (eq sb :set) :exact)
                        `(cartesian ,ca ,cb)
                        (union-equal ha hb) nil nil))
                   (:or
                    (mv nil
                        `(or ,(spec-call a x) ,(spec-call b x))
                        (and (eq sa :set) (eq sb :set) :exact)
                        `(union2 ,ca ,cb)
                        (union-equal ha hb) nil nil))
                   (otherwise ; :and
                    (mv nil
                        `(and ,(spec-call a x) ,(spec-call b x))
                        (and (or (eq sa :set) (eq sb :set)) :bound)
                        (if (eq sa :set) ca cb)
                        (if (eq sa :set) ha hb)
                        a nil)))))))
       (if (eq op :sub)
           (let ((m (spec-check a wrld)))
             (if m
                 (mv m nil nil nil nil nil nil)
               (mv-let (sa ca ha)
                 (spec-carrier a wrld)
                 (mv nil
                     `(and ,(spec-call a x) ,b)
                     (and (eq sa :set) :bound) ca ha a nil))))
         (mv nil body nil nil nil nil nil))))
    (& (mv nil body nil nil nil nil nil))))

(defun deftypez-fn (name formals rest ctx state)
  (declare (xargs :mode :program :stobjs state))
  (let* ((wrld (w state))
         (body-p (and (consp rest) (not (keywordp (car rest)))))
         (body (and body-p (car rest)))
         (opts (if body-p (cdr rest) rest)))
    (cond
     ((not (and (symbolp name) (symbol-listp formals) (consp formals)
                (no-duplicatesp-eq formals)))
      (er soft ctx
          "Deftypez needs a name and a non-empty list of distinct variables ~
           (x p1 ... pk), but got ~x0 and ~x1."
          name formals))
     ((not (keyword-value-listp opts))
      (er soft ctx "After the body, deftypez takes only keyword options: ~x0."
          opts))
     ((not (subsetp-eq (evens opts)
                       '(:set :bound :hyps :is-set :hints :proper-class
                              :proper-class-hyps :proper-class-hints
                              :proper-class-witness)))
      (er soft ctx "Unknown deftypez option among ~x0." (evens opts)))
     ((and (not body-p)
           (not (and (function-symbolp name wrld)
                     (equal (len (formals name wrld)) (len formals)))))
      (er soft ctx
          "Deftypez ~x0 has no body, so ~x0 must be an existing function of ~
           ~x1 argument~#2~[~/s~]."
          name (len formals) (if (= (len formals) 1) 0 1)))
     (t
      (let* ((x (car formals))
             (params (cdr formals))
             (u-set (cadr (assoc-keyword :set opts)))
             (u-bound (cadr (assoc-keyword :bound opts)))
             (u-hyps (cadr (assoc-keyword :hyps opts)))
             (is-set (cadr (assoc-keyword :is-set opts)))
             (hints (cadr (assoc-keyword :hints opts)))
             (pc (cadr (assoc-keyword :proper-class opts)))
             (pc-hyps (cadr (assoc-keyword :proper-class-hyps opts)))
             (pc-hints (cadr (assoc-keyword :proper-class-hints opts)))
             (pc-witness (cadr (assoc-keyword :proper-class-witness opts))))
        (mv-let (m pred-body kind0 carrier0 thyps parent enable)
          (deftypez-body body x wrld)
          (cond
           (m (er soft ctx "~@0" m))
           ((and u-set u-bound)
            (er soft ctx "Give at most one of :set and :bound."))
           (t
            (er-let* ((uhyps (acl2::translate-term-lst u-hyps t t t ctx wrld
                                                       state)))
              (let* ((kind (cond (u-set :exact) (u-bound :bound) (t kind0)))
                     (cterm (cond (u-set u-set) (u-bound u-bound) (t carrier0)))
                     (hyps (union-equal thyps uhyps))
                     (carrier (ztype-name name "$CARRIER"))
                     (thm (ztype-name name "$CARRIER-IN"))
                     (bound-thm (ztype-name name "$BOUND"))
                     (call (cons name formals))
                     (s (fresh-var 's formals))
                     (is-set-formula
                      `(exists ,s (forall ,x (equal (in ,x ,s) ,call)))))
                (cond
                 ((and is-set (not kind))
                  (er soft ctx
                      "~x0 is declared :is-set t, but no carrier set is known ~
                       for it.  Give :set S (a set whose elements are exactly ~
                       those of the type) or :bound B (a set containing every ~
                       element of the type), or build the type from types ~
                       that are sets."
                      name))
                 ((and pc kind (null pc-hyps))
                  (er soft ctx
                      "~x0 has a carrier, so it can be declared :proper-class ~
                       only under :proper-class-hyps, which must contradict ~
                       its :hyps ~x1."
                      name hyps))
                 (t
                  (value
                   (append
                    (and body-p
                         `((defunz ,name ,formals ,pred-body)))
                    (and parent
                         `((defthmz ,(ztype-name name "$PARENT")
                             (implies ,call ,(spec-call parent x))
                             :hints (("Goal" :in-theory (enable ,name)))
                             :rule-classes :forward-chaining)))
                    (case kind
                      (:exact
                       `((defunz ,carrier ,params ,cterm)
                         (defthmz ,thm
                           ,(conj-hyps hyps `(equal (in ,x (,carrier ,@params))
                                                    ,call))
                           :hints ,(or hints
                                       `(("Goal" :in-theory
                                          (enable ,@(and body-p
                                                         (not (quant-form-p
                                                               body))
                                                         (list name))
                                                  ,carrier ,@enable))
                                         ,@(and body-p (quant-form-p body)
                                                '((quant-rewrite))))))))
                      (:bound
                       `((defthmz ,bound-thm
                           ,(conj-hyps (append hyps (list call))
                                       `(in ,x ,cterm))
                           ,@(and hints `(:hints ,hints)))
                         (defunz ,carrier ,params (zsub ,x ,cterm ,call))
                         (defthmz ,thm
                           ,(conj-hyps hyps `(equal (in ,x (,carrier ,@params))
                                                    ,call))
                           :hints (("Goal" :in-theory (enable ,carrier)))))))
                    (and kind
                         `((in-theory (disable ,carrier (:e ,carrier)))
                           (with-props-of
                            (,carrier ,@params)
                            (defthmz ,(ztype-name name "$IS-SET")
                              ,(conj-hyps hyps is-set-formula)
                              :hints ((witness (,carrier ,@params)))))))
                    (and pc
                         `((defthmz ,(ztype-name name "$NOT-CARRIER")
                             ,(conj-hyps pc-hyps
                                         `(not (forall ,x (equal (in ,x ,s)
                                                                 ,call))))
                             :hints ,(append
                                      (and pc-witness
                                           `((witness ,pc-witness)))
                                      pc-hints))
                           (defthmz ,(ztype-name name "$PROPER-CLASS")
                             ,(conj-hyps pc-hyps `(not ,is-set-formula)))))
                    `((with-props-of
                       ,(and kind `(,carrier ,@params))
                       (table ztype-table ',name
                             '((:formals . ,formals)
                               (:carrier . ,(and kind carrier))
                               (:hyps . ,hyps)
                               (:status . ,(cond (kind :set)
                                                 (pc :proper-class)
                                                 (t :class)))
                               (:parent . ,parent)
                               (:thm . ,(cond
                                         (kind thm)
                                         (pc (ztype-name name
                                                         "$PROPER-CLASS"))
                                         (t nil)))))
                       :table)
                      (value-triple ',name))))))))))))))))

(defmacro deftypez (name formals &rest rest)
  `(make-event
    (er-let* ((evs (deftypez-fn ',name ',formals ',rest 'deftypez state)))
      (value (cons 'progn evs)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
;;; Defunt: typed definitions
;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defun typed-formals-check (tfs seen wrld)

; Nil or a message.  Each element of tfs is (v spec); the arguments of spec
; must be terms whose variables are among the earlier formals, seen.

  (declare (xargs :mode :program))
  (if (endp tfs)
      nil
    (let ((tf (car tfs)))
      (if (not (and (consp tf) (symbolp (car tf)) (consp (cdr tf))
                    (null (cddr tf))))
          (msg "Each typed formal must be (var type), but ~x0 is not." tf)
        (let ((m (spec-check (cadr tf) wrld)))
          (if m
              m
            (mv-let (erp targs)
              (acl2::translate-cmp (cons 'list (spec-args (cadr tf)))
                                   t t t 'defunt wrld
                                   (acl2::default-state-vars nil))
              (cond
               (erp (msg "The type arguments of ~x0 do not translate." tf))
               ((not (subsetp-eq (acl2::all-vars targs) seen))
                (msg "The type of ~x0, ~x1, mentions ~&2, but a type may ~
                      mention only earlier formals~@3."
                     (car tf) (cadr tf)
                     (set-difference-eq (acl2::all-vars targs) seen)
                     (if seen
                         (msg " (here ~&0)" (reverse seen))
                       " (here there are none)")))
               (t (typed-formals-check (cdr tfs) (cons (car tf) seen)
                                       wrld))))))))))

(defun defunt-split-opts (opts)

; (mv ret ret-hints guard-types other-opts)

  (declare (xargs :mode :program))
  (mv (cadr (assoc-keyword :ret opts))
      (cadr (assoc-keyword :ret-hints opts))
      (cadr (assoc-keyword :guard-types opts))
      (zq-remove-keywords '(:ret :ret-hints :guard-types) opts)))

(defun defunt-fn (name tformals rest ctx state)
  (declare (xargs :mode :program :stobjs state))
  (let ((wrld (w state)))
    (cond
     ((not (true-listp tformals))
      (er soft ctx "The formals of defunt must be a list of (var type)."))
     ((typed-formals-check tformals nil wrld)
      (er soft ctx "~@0" (typed-formals-check tformals nil wrld)))
     (t
      (mv-let (dcls body opts)
        (zq-split-defunz rest)
        (if (not (keyword-value-listp opts))
            (er soft ctx "After the body, only keyword options: ~x0." opts)
          (mv-let (ret ret-hints guard-types opts)
            (defunt-split-opts opts)
            (let* ((vars (strip-cars tformals))
                   (specs (strip-cadrs tformals))
                   (hyps (spec-calls tformals :all))
                   (m (and ret (spec-check ret wrld))))
              (cond
               (m (er soft ctx "~@0" m))
               (t
                (value
                 (append
                  `((defunz ,name ,vars
                      ,@(and guard-types
                             `((declare (xargs :guard (and ,@hyps)))))
                      ,@(and (not (zsub-form-p body))
                             (not (zimg-form-p body))
                             `((declare (ignorable ,@vars))))
                      ,@dcls ,body ,@opts))
                  (and ret
                       `((defthmz ,(packn-pos (list name '$ret) name)
                           ,(conj-hyps hyps (spec-call ret (cons name vars)))
                           ,@(and ret-hints `(:hints ,ret-hints)))))
                  `((table zsig-table ',name
                           '((:formals . ,vars)
                             (:types . ,specs)
                             (:ret . ,ret)))
                    (value-triple ',name))))))))))))))

(defmacro defunt (name tformals &rest rest)
  `(make-event
    (er-let* ((evs (defunt-fn ',name ',tformals ',rest 'defunt state)))
      (value (cons 'progn evs)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
;;; The hook for :gen-set
;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; (zdomain fn wrld) returns (mv msg info).  If msg is nil, info is an alist:
;
;   :dom   a term for the domain set: for one argument v, the carrier of its
;          type; for several, the set of argument lists (v1 ... vn), as in
;          zify*: (cartesian S1 (cartesian S2 ... (singleton nil))), or, when a
;          type depends on earlier arguments, a dependent sum written with
;          inline zimg and union, to be elaborated by defunz
;   :var   a variable for an element of :dom
;   :args  terms over :var for the arguments: (:var) for one argument, else
;          (car :var), (car (cdr :var)), ...
;   :hyps  hypotheses (untranslated) under which :dom is the domain: the
;          :hyps of the types, those that mention arguments quantified over
;          the earlier arguments
;   :props the props of the carriers of the argument types (cartesian and
;          the dependent sum add their own, which defthmz finds from :dom)
;   :graph a suggested body for the graph, (zimg var dom (cons var (fn . args)))
;
; If an argument's type is not known to be a set, msg says so (and whether it
; is proved to be a proper class).

(defun zdomain-var (vars)
  (declare (xargs :mode :program))
  (fresh-var 'p vars))

(defun nth-arg-terms (v n)

; (car v), (car (cdr v)), ... for n arguments.

  (declare (xargs :mode :program))
  (if (zp n)
      nil
    (cons `(car ,v) (nth-arg-terms `(cdr ,v) (1- n)))))

(defun zdomain-hyps (hyps earlier tformals)

; Each hyp that mentions earlier formals becomes (forall vars (implies types
; hyp)), quantified over the earlier formals it mentions and constrained by
; their types.

  (declare (xargs :mode :program))
  (if (endp hyps)
      nil
    (let* ((h (car hyps))
           (vs (intersection-eq (acl2::all-vars h) earlier))
           (rest (zdomain-hyps (cdr hyps) earlier tformals)))
      (cons (if vs
                `(forall ,vs
                         (implies (and ,@(spec-calls tformals vs)) ,h))
              h)
            rest))))

(defun zdomain-tail (tfs later-vars wrld)

; (mv msg dom hyps) for the set of lists of the arguments in tfs, given that
; the arguments in later-vars... (unused) come after.  Each element of tfs is
; (v spec).

  (declare (xargs :mode :program)
           (ignore later-vars))
  (if (endp tfs)
      (mv nil '(singleton nil) nil)
    (let* ((tf (car tfs))
           (v (car tf))
           (spec (cadr tf)))
      (mv-let (status carrier hyps)
        (spec-carrier spec wrld)
        (if (not (eq status :set))
            (mv (msg "cannot zify: the domain is ~@0.  The argument ~x1 has ~
                      type ~x2, which ~@3."
                     (if (eq status :proper-class)
                         "a proper class"
                       "not known to be a set (it may be a proper class)")
                     v spec
                     (if (eq status :proper-class)
                         (msg "is proved to be a proper class (~x0)"
                              (ztype-get :thm (spec-name spec) wrld))
                       "is not known to be a set: give it a carrier with ~
                        deftypez :set or :bound"))
                nil nil)
          (mv-let (m dom-rest hyps-rest)
            (zdomain-tail (cdr tfs) nil wrld)
            (if m
                (mv m nil nil)
              (let ((dependent
                     (spec-mentions v (cdr tfs))))
                (mv nil
                    (if dependent
                        (let ((tl (fresh-var 'tl (strip-cars tfs))))
                          `(union (zimg ,v ,carrier
                                        (zimg ,tl ,dom-rest (cons ,v ,tl)))))
                      `(cartesian ,carrier ,dom-rest))
                    (append hyps hyps-rest))))))))))

(defun specs-props (specs wrld)

; The props recorded for the types of specs (those of their carriers).

  (declare (xargs :mode :program))
  (if (endp specs)
      nil
    (union-eq (ztype-get :props (spec-name (car specs)) wrld)
              (specs-props (cdr specs) wrld))))

(defun zdomain (fn wrld)
  (declare (xargs :mode :program))
  (let ((sig (cdr (assoc-eq fn (table-alist 'zsig-table wrld)))))
    (if (null sig)
        (mv (msg "~x0 has no signature: define it with defunt, giving the ~
                  type of each argument."
                 fn)
            nil)
      (let* ((vars (cdr (assoc-eq :formals sig)))
             (specs (cdr (assoc-eq :types sig)))
             (tformals (pairlis$ vars (pairlis$ specs nil)))
             (v (zdomain-var vars)))
        (if (and (consp vars) (null (cdr vars)))
            (mv-let (status carrier hyps)
              (spec-carrier (car specs) wrld)
              (if (eq status :set)
                  (mv nil `((:dom . ,carrier)
                            (:var . ,v)
                            (:args ,v)
                            (:hyps . ,hyps)
                            (:props . ,(specs-props specs wrld))
                            (:graph . (zimg ,v ,carrier (cons ,v (,fn ,v))))))
                (mv-let (m d h)
                  (zdomain-tail tformals nil wrld)
                  (declare (ignore d h))
                  (mv m nil))))
          (mv-let (m dom hyps)
            (zdomain-tail tformals nil wrld)
            (if m
                (mv m nil)
              (let ((args (nth-arg-terms v (len vars))))
                (mv nil
                    `((:dom . ,dom)
                      (:var . ,v)
                      (:args . ,args)
                      (:hyps . ,(zdomain-hyps hyps vars tformals))
                      (:props . ,(specs-props specs wrld))
                      (:graph . (zimg ,v ,dom (cons ,v (,fn ,@args))))))))))))))

(defmacro show-zdomain (fn)
  `(make-event
    (mv-let (m info)
      (zdomain ',fn (w state))
      (if m
          (er soft 'show-zdomain "~@0" m)
        (value `(value-triple ',info))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
;;; Basic types
;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Domains of functions of several arguments end in (singleton nil).  The
; executable counterpart of singleton cannot run (pair is constrained), so
; ACL2's attempts to evaluate (singleton nil) leave a hidden comment in
; place of it.  We reason about singleton by in-singleton instead.

(defthmz in-singleton
  (equal (in a (singleton x))
         (equal a x))
  :hints (("Goal" :in-theory (enable singleton))))

(defthmz singleton-not-0
  (not (equal (singleton x) 0))
  :hints (("Goal" :in-theory (enable singleton))))

(in-theory (disable singleton (:e singleton)))

; All sets (every ACL2 object is a set here): a proper class.  If s contained
; every set, s would be in s, contradicting Regularity: (min-in (singleton s))
; is s, and s is in s.

(defunz all (x)
  (declare (ignore x))
  t)

(defthmz not-in-self
  (not (in s s))
  :hints (("Goal" :use ((:instance min-in-2 (a s) (z (singleton s)))
                        (:instance min-in-1 (z (singleton s))))
           :in-theory (e/d (singleton) (min-in-1 min-in-2)))))

(deftypez all (x)
  :proper-class t
  :proper-class-witness s)
