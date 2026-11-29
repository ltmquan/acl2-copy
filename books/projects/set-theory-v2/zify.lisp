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

;;; The macro

(defun zify-fn-parts (fn wrld)

; (mv erp x params call): the argument, the parameters and the call of fn.

  (declare (xargs :mode :program))
  (cond ((and (symbolp fn)
              (acl2::function-symbolp fn wrld)
              (eql (len (acl2::formals fn wrld)) 1))
         (mv nil 'x nil (list fn 'x)))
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

(defun zify-instances (name call dom x fn-call wrld)

; The funp, dom and apply theorems, as functional instances, under the props
; of call.

  (declare (xargs :mode :program))
  (let* ((props (cons 'zfc (set-difference-eq (zq-theorem-props call wrld)
                                              '(zfc))))
         (prop `(and ,@(pairlis$ props (make-list (len props))))))
    `(progn
       (defthmz ,(zify-name "FUNP-" name "")
         (funp ,call)
         :props ,props
         :hints (("Goal" :use (,(zify-fi 'zify-g-funp prop dom call x
                                         fn-call)))))
       (defthmz ,(zify-name "DOM-" name "")
         (equal (dom ,call) ,dom)
         :props ,props
         :hints (("Goal" :use (,(zify-fi 'zify-g-dom-is prop dom call x
                                         fn-call)))))
       (defthmz ,(zify-name "" name (concatenate 'string "-IS-"
                                                 (symbol-name (car fn-call))))
         (implies (in ,x ,dom)
                  (equal (apply ,call ,x) ,fn-call))
         :props ,props
         :hints (("Goal" :use (,(zify-fi 'zify-g-apply prop dom call x
                                         fn-call))))))))

(defun zify-events (name fn dom args ctx state)
  (declare (xargs :mode :program :stobjs state))
  (let ((wrld (w state)))
    (mv-let (msg x params fn-call)
      (zify-fn-parts fn wrld)
      (if msg
          (er soft ctx "~@0" msg)
        (er-let* ((tdom (acl2::translate dom t nil t ctx wrld state)))
          (let* ((dom-vars (term-vars-in-order tdom nil)))
            (cond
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
                  "The domain ~x0 mentions ~&1, which must be among the ~
                   parameters of ~x2 or in :args."
                  dom (set-difference-eq dom-vars (append params args)) fn))
             ((or (eq x 'p) (member-eq 'p params) (member-eq 'p args))
              (er soft ctx
                  "Zify uses the variable P for pairs, so ~x0 and :args may ~
                   not use it."
                  fn))
             (t
              (let* ((args (append params args))
                     (call (cons name args))
                     (f (car fn-call))
                     (has-def (getpropc f 'acl2::def-bodies nil wrld))
                     (in-name (zify-name "IN-" name "")))
                (value
                 `(progn
                    (defunz ,name ,args
                      (zimg ,x ,dom (cons ,x ,fn-call)))
                    (encapsulate
                      ()
                      ,@(and has-def `((local (in-theory (disable ,f)))))
                      (defthmz ,in-name
                        (equal (in p ,call)
                               (and (consp p)
                                    (in (car p) ,dom)
                                    (equal (cdr p)
                                           ,(acl2::sublis-var
                                             (list (cons x '(car p)))
                                             fn-call))))
                        :hints ((quant-rewrite))))
                    (in-theory (disable ,name))
                    (make-event
                     (value (zify-instances ',name ',call ',tdom ',x
                                            ',fn-call (w state))))
                    (zq-show-theorems
                     ,name
                     (,in-name
                      ,(zify-name "FUNP-" name "")
                      ,(zify-name "DOM-" name "")
                      ,(zify-name "" name
                                  (concatenate 'string "-IS-"
                                               (symbol-name f))))))))))))))))

(defmacro zify (name fn &key dom args)

; As in Matt's zify: (name v2 ... vk . args) is the function, where v2 ...
; vk are the parameters of fn and args contains the other variables of dom.

  (if (null dom)
      `(make-event (er soft 'zify "Zify needs a domain, :dom, for ~x0."
                       ',name))
    `(make-event (zify-events ',name ',fn ',dom ',args 'zify state))))
