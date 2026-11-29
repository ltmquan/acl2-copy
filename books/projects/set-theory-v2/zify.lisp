; License: A 3-clause BSD license.  See the LICENSE file distributed with ACL2.

(in-package "ZF")

; Zify: the set-theoretic function of an ACL2 function, on a given domain.
;
; (zify name fn :dom dom :args args) defines (name v2 ... vk . args), the
; graph of fn on dom,
;
;   (zimg x dom (cons x (fn x v2 ... vk)))
;
; that is, Replacement applied to x |-> (x . (fn x ...)), so no codomain is
; needed.  Fn is a unary function symbol, or a call (f x v2 ... vk) of an ACL2
; function on distinct variables, whose first argument is the argument of the
; set-theoretic function and whose others are parameters.  As in Matt's
; zify, the function is (name v2 ... vk . args): the parameters of fn, then
; :args, which must contain the other variables of dom.  The generated
; theorems, with (name . args) standing for that call, each under its props:
;
;   in-name    (in p (name . args)) = (and (consp p) (in (car p) dom)
;                                          (equal (cdr p) (fn (car p) ...)))
;   funp-name  (funp (name . args))
;   dom-name   (dom (name . args)) = dom
;   name-is-fn (in x dom) => (apply (name . args) x) = (fn x ...)
;
; and, with :ran ran (a codomain, which may mention the parameters and
; :args):
;
;   ran-name   (subset (ran (name . args)) ran), with the obligation that fn
;              maps dom into ran (hints for it: :ran-hints)
;
; As in Matt's zify, :props (zero-ary props) and :xhyps (terms in the
; parameters and :args) are forced hypotheses of all of these but in-name.
; Also as there, the pair variable p can be changed with :var, a unary
; symbol fn has argument fn-arg, a function returning (mv v1 ... vk) is
; treated as returning (list v1 ... vk), and output is off unless :verbose
; (the generated theorems are still printed).  As in Matt's zify, :dom
; defaults to (acl2), the set of ACL2 objects, which needs the book acl2.
;
; In-name is proved with quant-rewrite, with fn disabled when it has a
; definition; the others are functional instances of the zify-g-* theorems
; below.  Name is disabled after in-name.

(include-book "functions")

;;; The generic graph

(encapsulate
  (((zify-g-prop) => *)
   ((zify-g-dom) => *)
   ((zify-g-graph) => *)
   ((zify-g-fn *) => *))
  (local (defun zify-g-prop () nil))
  (local (defun zify-g-dom () 0))
  (local (defun zify-g-graph () 0))
  (local (defun zify-g-fn (x) x))
  (defthm zify-g-in
    (implies (zify-g-prop)
             (equal (in p (zify-g-graph))
                    (and (consp p)
                         (in (car p) (zify-g-dom))
                         (equal (cdr p) (zify-g-fn (car p))))))))

(defthmz zify-g-funp
  (implies (zify-g-prop)
           (funp (zify-g-graph)))
  :hints (("Goal" :in-theory (enable funp relationp))))

(defthmz zify-g-in-dom
  (implies (and (zify-g-prop)
                (in x (zify-g-dom)))
           (in x (dom (zify-g-graph))))
  :hints (("Goal" :use (:instance in-dom-intro
                                  (y (zify-g-fn x)) (r (zify-g-graph))))))

(defthmz zify-g-dom-subset
  (implies (zify-g-prop)
           (subset (dom (zify-g-graph)) (zify-g-dom)))
  :hints (("Goal" :in-theory (enable dom$in))))

(defthmz zify-g-subset-dom
  (implies (zify-g-prop)
           (subset (zify-g-dom) (dom (zify-g-graph))))
  :hints (("Goal" :in-theory (disable dom$in))))

(defthmz zify-g-dom-is
  (implies (zify-g-prop)
           (equal (dom (zify-g-graph)) (zify-g-dom)))
  :hints (("Goal" :in-theory (enable extensionality))))

(defthmz zify-g-apply
  (implies (and (zify-g-prop)
                (in x (zify-g-dom)))
           (equal (apply (zify-g-graph) x) (zify-g-fn x)))
  :hints (("Goal" :use ((:instance in-funp (f (zify-g-graph))
                                   (p (cons x (zify-g-fn x))))))))

;;; The codomain, only for :ran.  It is in its own encapsulate, so that
;;; instantiating the theorems above needs no codomain.  Zify-g-ran-prop
;;; stands for the props of the codomain; its witness nil makes the constraint
;;; trivial here.  Instantiating it costs the obligation that fn maps the
;;; domain into the codomain.

(encapsulate
  (((zify-g-ran-prop) => *)
   ((zify-g-ran) => *))
  (local (defun zify-g-ran-prop () nil))
  (local (defun zify-g-ran () 0))
  (defthm zify-g-maps-to-ran
    (implies (and (zify-g-ran-prop)
                  (zify-g-prop)
                  (in x (zify-g-dom)))
             (in (zify-g-fn x) (zify-g-ran)))))

(defthmz zify-g-ran-subset
  (implies (and (zify-g-ran-prop)
                (zify-g-prop))
           (subset (ran (zify-g-graph)) (zify-g-ran)))
  :hints (("Goal" :in-theory (enable ran$in))))

;;; The macro

(defun zify-pkg-witness (fn)

; The symbol for the package of names made from fn: fn, unless it is in the
; COMMON-LISP package (such as car), where names cannot be defined or bound.

  (declare (xargs :guard (symbolp fn)))
  (if (equal (symbol-package-name fn) "COMMON-LISP")
      'zify
    fn))

(defun zify-fn-parts (fn wrld)

; (mv erp x params call): the argument, the parameters and the call of fn.

  (declare (xargs :mode :program))
  (cond ((and (symbolp fn)
              (acl2::function-symbolp fn wrld)
              (eql (len (acl2::formals fn wrld)) 1))
         (let ((x (packn-pos (list fn "-ARG") (zify-pkg-witness fn))))
           (mv nil x nil (list fn x))))
        ((and (consp fn)
              (symbolp (car fn))
              (acl2::function-symbolp (car fn) wrld)
              (consp (cdr fn))
              (symbol-listp (cdr fn))
              (no-duplicatesp-eq (cdr fn))
              (eql (len (cdr fn)) (len (acl2::formals (car fn) wrld))))
         (mv nil (cadr fn) (cddr fn) fn))
        (t (mv (msg "~x0 must be a unary function symbol, or a call of a ~
                     function on distinct variables."
                    fn)
               nil nil nil))))

(defun zify-mv (fn-call wrld)

; Fn-call as a single value: (mv-list k fn-call) if it returns k > 1 values,
; which in the logic is fn-call.  As in Matt's zify, a function returning (mv
; v1 ... vk) is treated as returning (list v1 ... vk).

  (declare (xargs :mode :program))
  (let ((k (len (acl2::stobjs-out (car fn-call) wrld))))
    (if (> k 1)
        `(mv-list ,k ,fn-call)
      fn-call)))

(defun zify-name (prefix name suffix)
  (declare (xargs :mode :program))
  (packn-pos (list prefix name suffix) name))

(defun zify-fi (thm prop dom call x fn-call)
  (declare (xargs :mode :program))
  `(:functional-instance ,thm
                         (zify-g-prop (lambda () ,prop))
                         (zify-g-dom (lambda () ,dom))
                         (zify-g-graph (lambda () ,call))
                         (zify-g-fn (lambda (,x) ,fn-call))))

(defun zify-implies (hyps concl)
  (declare (xargs :mode :program))
  (cond ((null hyps) concl)
        ((null (cdr hyps)) `(implies ,(car hyps) ,concl))
        (t `(implies (and ,@hyps) ,concl))))

(defun zify-props-conj (props)
  (declare (xargs :mode :program))
  (if props
      `(and ,@(pairlis$ props (make-list (len props))))
    t))

(defun zify-instances (name call dom x fn-call fn-call1 ran ran-hints uprops
                             xhyps has-def wrld)

; The funp, dom and apply theorems, as functional instances, under the props
; of call, the user's props uprops and the hypotheses xhyps.  The generic
; prop is instantiated with all of them.

  (declare (xargs :mode :program))
  (let* ((props (cons 'zfc
                      (set-difference-eq
                       (union-eq uprops
                                 (zq-theorem-props (cons 'list (cons call xhyps))
                                                   wrld))
                       '(zfc))))
         (prop `(and ,@(pairlis$ props (make-list (len props))) ,@xhyps))
         (fhyps (pairlis-x1 'force (pairlis$ xhyps nil))))
    `(progn
       (defthmz ,(zify-name "FUNP-" name "")
         ,(zify-implies fhyps `(funp ,call))
         :props ,props
         :hints (("Goal" :use (,(zify-fi 'zify-g-funp prop dom call x
                                         fn-call1))
                  ,@(and has-def
                         `(:in-theory (disable ,(car fn-call)))))))
       (defthmz ,(zify-name "DOM-" name "")
         ,(zify-implies fhyps `(equal (dom ,call) ,dom))
         :props ,props
         :hints (("Goal" :use (,(zify-fi 'zify-g-dom-is prop dom call x
                                         fn-call1))
                  ,@(and has-def
                         `(:in-theory (disable ,(car fn-call)))))))
       (defthmz ,(zify-name "" name (concatenate 'string "-IS-"
                                                 (symbol-name (car fn-call))))
         ,(zify-implies (cons `(in ,x ,dom) fhyps)
                        `(equal (apply ,call ,x) ,fn-call))
         :props ,props
         :hints (("Goal" :use (,(let ((fi (zify-fi 'zify-g-apply prop dom call x
                                                  fn-call1)))
                                 (if (eq x 'x) fi `(:instance ,fi (x ,x)))))
                  ,@(and has-def
                         `(:in-theory (disable ,(car fn-call)))))))
       ,@(and ran
              (let* ((rprops (zq-theorem-props ran wrld))
                     (all (append props (set-difference-eq rprops props))))
                `((defthmz ,(zify-name "RAN-" name "")
                    ,(zify-implies fhyps `(subset (ran ,call) ,ran))
                    :props ,all
                    :hints (("Goal"
                             :use ((:functional-instance
                                    zify-g-ran-subset
                                    (zify-g-ran-prop
                                     (lambda () ,(zify-props-conj rprops)))
                                    (zify-g-ran (lambda () ,ran))
                                    (zify-g-prop (lambda () ,prop))
                                    (zify-g-dom (lambda () ,dom))
                                    (zify-g-graph (lambda () ,call))
                                    (zify-g-fn (lambda (,x) ,fn-call1))))
                             ,@(cdr (assoc-equal "Goal" ran-hints)))
                            ,@(remove1-assoc-equal "Goal" ran-hints)))))))))

(defun zify-translate-list (terms ctx wrld state)
  (declare (xargs :mode :program :stobjs state))
  (if (endp terms)
      (value nil)
    (er-let* ((first (acl2::translate (car terms) t nil t ctx wrld state))
              (rest (zify-translate-list (cdr terms) ctx wrld state)))
      (value (cons first rest)))))

(defun zify-quiet (verbose form)

; As in Matt's zify, output other than errors is off unless :verbose.  The
; generated theorems are still printed, after.

  (declare (xargs :mode :program))
  (if verbose
      form
    `(with-output :off (:other-than error) :gag-mode nil ,form)))

(defun zify-events (name fn dom args ran ran-hints props xhyps var verbose ctx
                          state)
  (declare (xargs :mode :program :stobjs state))
  (let ((wrld (w state)))
    (mv-let (msg x params fn-call)
      (zify-fn-parts fn wrld)
      (if msg
          (er soft ctx "~@0" msg)
        (er-let* ((tdom (acl2::translate dom t nil t ctx wrld state))
                  (tran (if ran
                            (acl2::translate ran t nil t ctx wrld state)
                          (value nil)))
                  (txhyps (if (true-listp xhyps)
                              (zify-translate-list xhyps ctx wrld state)
                            (er soft ctx ":Xhyps must be a list of terms, ~
                                          but it is ~x0."
                                xhyps))))
          (let* ((dom-vars (term-vars-in-order
                            (if tran (list 'cons tdom tran) tdom) nil))
                 (xhyps-vars (term-vars-in-order (cons 'list txhyps) nil)))
            (cond
             ((not (symbol-listp props))
              (er soft ctx ":Props must be a list of symbols, but it is ~x0."
                  props))
             ((not (subsetp-eq props (strip-cars (table-alist 'zfc-table
                                                              wrld))))
              (er soft ctx
                  ":Props must be props of the zfc table, but ~&0 ~#0~[is~/are~] ~
                   not."
                  (set-difference-eq props
                                     (strip-cars (table-alist 'zfc-table
                                                              wrld)))))
             ((member-eq x dom-vars)
              (er soft ctx
                  "The argument ~x0 of ~x1 occurs in the domain ~x2."
                  x fn dom))
             ((not (and (symbol-listp args)
                        (no-duplicatesp-eq (append params args))
                        (not (member-eq x args))))
              (er soft ctx
                  ":Args must be distinct variables, other than the argument ~
                   ~x0 and the parameters of ~x1, but it is ~x2."
                  x fn args))
             ((not (subsetp-eq dom-vars (append params args)))
              (er soft ctx
                  "The domain ~x0~@1 mentions ~&2, which must be among the ~
                   parameters of ~x3 or in :args."
                  dom
                  (if ran (msg " or the codomain ~x0" ran) "")
                  (set-difference-eq dom-vars (append params args)) fn))
             ((not (subsetp-eq xhyps-vars (append params args)))
              (er soft ctx
                  "The :xhyps mention ~&0, which must be among the parameters ~
                   of ~x1 or in :args."
                  (set-difference-eq xhyps-vars (append params args)) fn))
             ((not (and (symbolp var) var (not (eq var t))))
              (er soft ctx ":Var must be a variable, but it is ~x0." var))
             ((or (eq x var) (member-eq var params) (member-eq var args)
                  (member-eq var dom-vars) (member-eq var xhyps-vars))
              (er soft ctx
                  "The pair variable ~x0 (:var) must not occur in ~x1, :args, ~
                   the domain, the codomain or :xhyps."
                  var fn))
             (t
              (let* ((args (append params args))
                     (call (cons name args))
                     (f (car fn-call))
                     (fn-call1 (zify-mv fn-call wrld))
                     (show `(zq-show-theorems
                             ,name
                             (,(zify-name "IN-" name "")
                              ,(zify-name "FUNP-" name "")
                              ,(zify-name "DOM-" name "")
                              ,(zify-name "" name
                                          (concatenate 'string "-IS-"
                                                       (symbol-name f)))
                              ,@(and ran (list (zify-name "RAN-" name ""))))))
                     (has-def (getpropc f 'acl2::def-bodies nil wrld))
                     (in-name (zify-name "IN-" name "")))
                (value
                 `(progn
                   ,(zify-quiet
                     verbose
                     `(progn
                    (defunz ,name ,args
                      (zimg ,x ,dom (cons ,x ,fn-call1)))
                    (encapsulate
                      ()
                      ,@(and has-def `((local (in-theory (disable ,f)))))
                      (defthmz ,in-name
                        (equal (in ,var ,call)
                               (and (consp ,var)
                                    (in (car ,var) ,dom)
                                    (equal (cdr ,var)
                                           ,(acl2::sublis-var
                                             (list (cons x `(car ,var)))
                                             fn-call1))))
                        :hints ((quant-rewrite))))
                    (in-theory (disable ,name (:e ,name)))
                    (make-event
                     (value (zify-instances ',name ',call ',tdom ',x
                                            ',fn-call ',fn-call1 ',tran
                                            ',ran-hints ',props ',txhyps
                                            ',has-def (w state))))))
                   ,show)))))))))))

(defmacro zify-default-dom-check (ctx)

; The default domain (acl2) is defined in the book acl2, which includes this
; one.

  `(make-event
    (if (acl2::function-symbolp 'acl2 (w state))
        (value '(value-triple :invisible))
      (er soft ',ctx
          "Without :dom, the domain is (acl2), which needs the book acl2."))))

(defmacro zify (name fn &key dom args ran ran-hints props xhyps (var 'p)
                     verbose)

; As in Matt's zify: (name v2 ... vk . args) is the function, where v2 ...
; vk are the parameters of fn and args contains the other variables of dom.

  (let ((ev `(zify-events ',name ',fn ',(or dom '(acl2)) ',args ',ran
                          ',ran-hints ',props ',xhyps ',var ',verbose 'zify
                          state)))
    `(progn
       ,@(and (null dom) '((zify-default-dom-check zify)))
       ,(if verbose
            `(make-event ,ev)
          `(zq-quiet (er-let* ((ev ,ev)) (value (list ev))))))))

;;; Prodn and zify*, as in Matt's zify.lisp.
;;;
;;; (prodn s1 ... sk) is the set of true lists (x1 ... xk) with each xi in si:
;;; (cartesian s1 (cartesian s2 ... (cartesian sk (singleton nil)))).

(defun prodn-fn (lst)
  (if (endp lst)
      (singleton nil)
    (cartesian (car lst) (prodn-fn (cdr lst)))))

(in-theory (disable (:e prodn-fn)))

(defmacro prodn (&rest args)
  `(prodn-fn (list ,@args)))

(defun zify-nths (i k var)
  (declare (xargs :mode :program))
  (if (>= i k)
      nil
    (cons `(nth ,i ,var) (zify-nths (1+ i) k var))))

(defmacro zify* (name fn arity &key dom ran ran-hints props xhyps params args
                      (var 'p) verbose fn* (fn*-var 'du) fn*-dcls)

; As in Matt's zify*: fn is an ACL2 function of arity + (len params)
; arguments, and fn* is introduced, (fn* du . params) = (fn (nth 0 du) ...
; (nth arity-1 du) . params), so that (apply (name . params+args) (list x1
; ... xk)) = (fn x1 ... xk . params).  Dom is a set of argument lists, by
; default (prodn (acl2) ... (acl2)) with arity factors.  Fn* defaults to fn
; followed by *.

  (declare (xargs :guard (and (symbolp fn) (posp arity))))
  (let ((fn* (or fn* (packn-pos (list fn "*") (zify-pkg-witness fn))))
        (args (set-difference-eq args params)))
    `(progn
       ,@(and (null dom) '((zify-default-dom-check zify*)))
       (defun ,fn* (,fn*-var ,@params)
         ,@fn*-dcls
         (,fn ,@(zify-nths 0 arity fn*-var) ,@params))
       (zify ,name (,fn* ,fn*-var ,@params)
             :dom ,(or dom
                       `(prodn ,@(make-list arity :initial-element '(acl2))))
             ,@(and args (list :args args))
             ,@(and ran (list :ran ran))
             ,@(and ran-hints (list :ran-hints ran-hints))
             ,@(and props (list :props props))
             ,@(and xhyps (list :xhyps xhyps))
             :var ,var
             :verbose ,verbose))))
