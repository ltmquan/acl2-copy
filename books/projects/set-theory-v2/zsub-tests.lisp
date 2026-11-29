; License: A 3-clause BSD license.  See the LICENSE file distributed with ACL2.

(in-package "ZF")

(include-book "base")
(include-book "std/testing/must-fail" :dir :system)

;;; Definitions with a zsub at the top

(defunz tinter (a b)
  (zsub x a (in x b)))

(assert-event (equal (len (acl2::formals 'tinter (w state))) 2))
(assert-event (acl2::getpropc 'tinter$set$comprehension 'acl2::theorem nil
                              (w state)))
(assert-event (assoc-eq 'tinter$set$prop (table-alist 'zfc-table (w state))))

; The props of a theorem are found from its functions: tinter$set$prop here.
(defthmz in-tinter
  (equal (in z (tinter a b))
         (and (in z a) (in z b))))

(assert-event
 (equal (acl2::formula 'in-tinter nil (w state))
        '(implies (if (force (zfc)) (force (tinter$set$prop)) 'nil)
                  (equal (in z (tinter a b))
                         (if (in z a) (in z b) 'nil)))))

(defunz tdiff (a b)
  (zsub x a (not (in x b))))

; A quantifier in the condition.
(defunz tbig-tinter (f)
  (zsub x (union f)
        (forall y (implies (in y f) (in x y)))))

(defthmz in-tbig-tinter
  (implies (and (in z (tbig-tinter f))
                (in y f))
           (in z y))
  :hints ((quant::skosimp) (quant::inst?)))

;;; Set-builders inside formulas

; A set-builder with the formula of tinter becomes a call of tinter.
(defthmz zsub-is-tinter
  (equal (zsub y u (in y v))
         (tinter u v))
  :rule-classes nil)

(assert-event
 (equal (acl2::formula 'zsub-is-tinter nil (w state))
        '(implies (if (force (zfc)) (force (tinter$set$prop)) 'nil)
                  (equal (tinter u v) (tinter u v)))))

; A set-builder whose set is not a variable is looked up in general form, with
; the set as an argument: here it becomes a call of tinter.
(defthmz in-zsub-pair
  (equal (in z (zsub x (pair a b) (in x c)))
         (and (or (equal z a) (equal z b))
              (in z c))))

(assert-event
 (equal (cadr (caddr (acl2::formula 'in-zsub-pair nil (w state))))
        '(in z (tinter (pair a b) c))))

; A new set-builder gets a generated function and its prop.
(defthmz in-zsub-has
  (equal (in z (zsub x a (in c x)))
         (and (in z a) (in c z))))

(assert-event
 (let ((hyps (cadr (acl2::formula 'in-zsub-has nil (w state)))))
   (and (equal (car hyps) 'if)
        (equal (cadr hyps) '(force (zfc)))
        (equal (car (caddr hyps)) 'force))))

; The props of functions defined from sets are found through definitions.
(defunz self-tinter (a)
  (tinter a a))

(defthmz self-tinter-is-identity
  (equal (in z (self-tinter a))
         (in z a)))

(assert-event
 (acl2::member-equal '(force (tinter$set$prop))
                     (acl2::flatten-ands-in-lit
                      (cadr (acl2::formula 'self-tinter-is-identity nil
                                           (w state))))))

; Nested: a set-builder whose set is a set-builder.  The inner one is tinter;
; the outer one, with that set as an argument, is tdiff.
(defthmz in-nested-zsub
  (equal (in z (zsub x (zsub y a (in y b)) (not (in x c))))
         (and (in z a) (in z b) (not (in z c)))))

(assert-event
 (equal (cadr (caddr (acl2::formula 'in-nested-zsub nil (w state))))
        '(in z (tdiff (tinter a b) c))))

; A set-builder that is an instance of an earlier one, with a term in place of
; a variable, becomes a call of the earlier one's function.
(defunz trow (b x)
  (zimg y b (cons x y)))

(defthmz in-trow-car
  (implies (and (consp p) (in (cdr p) b))
           (in p (zimg y b (cons (car p) y))))
  :hints ((witness (cdr p))))

(assert-event
 (equal (caddr (acl2::formula 'in-trow-car nil (w state)))
        '(in p (trow b (car p)))))

;;; Display

(assert-event
 (let* ((wrld (w state))
        (name (zs-lookup (zs-key :zsub '(a c) 'x 'a '(in c x)) nil wrld)))
   (equal (zq-untranslate-preprocess (list name 'p 'x) wrld)
          '(zsub x1 p (in x x1)))))

;;; Errors and the table guard

; The variable of a set-builder must not occur free in its set.
(acl2::must-fail
 (thmz (equal (zsub x (pair x x) (in x c)) 0)))

; Zfc-table refuses an entry that does not name the event zsub-define makes.
(acl2::must-fail
 (table zfc-table 'tinter$set$prop '(zsub tinter$set (a b) x a (not (in x b)) nil)))

;;; Matching

; A definition used inline on a term: the set and the condition both mention
; the term, and the set-builder becomes a call of tbig-tinter.
(defthmz tbig-tinter-of-pair
  (equal (zsub x (union (pair a b))
               (forall y (implies (in y (pair a b)) (in x y))))
         (tbig-tinter (pair a b)))
  :rule-classes nil)

(assert-event
 (equal (caddr (acl2::formula 'tbig-tinter-of-pair nil (w state)))
        '(equal (tbig-tinter (pair a b)) (tbig-tinter (pair a b)))))

; A term in two places matches a function with two arguments.
(defthmz tinter-of-same
  (equal (zsub x (union c) (in x (union c)))
         (tinter (union c) (union c)))
  :rule-classes nil)

(assert-event
 (equal (caddr (acl2::formula 'tinter-of-same nil (w state)))
        '(equal (tinter (union c) (union c)) (tinter (union c) (union c)))))

; With :new-function :error, a set-builder that matches nothing is refused.
(table zq-settings :new-function :error)

(acl2::must-fail
 (thmz (equal (zsub x c (in c (pair x x))) 0)))

(table zq-settings :new-function :warn)

;;; A defunz set is a defun around its set function

; Tinter has a definition rule, the call of tinter$set.
(assert-event
 (equal (acl2::body 'tinter nil (w state)) '(tinter$set a b)))

; Disabled, tinter is opaque: its comprehension rule cannot be reached, and
; only theorems about tinter itself (here in-tinter) apply.
(acl2::must-fail
 (thmz (implies (and (in z a) (in z b)) (in z (tinter a b)))
       :hints (("Goal" :in-theory (disable tinter in-tinter)))))

(thmz (implies (and (in z a) (in z b)) (in z (tinter a b)))
      :hints (("Goal" :in-theory (disable tinter))))

; A set-builder with tinter's formula becomes a call of tinter, not of
; tinter$set.
(defthmz in-zsub-is-tinter
  (implies (and (in z u) (in z v))
           (in z (zsub y u (in y v))))
  :rule-classes nil)

(assert-event
 (equal (caddr (acl2::formula 'in-zsub-is-tinter nil (w state)))
        '(in z (tinter u v))))

; Defundz disables the wrapper.
(defundz tinter-d (a b)
  (zsub x a (and (in x b) (in x a))))

(assert-event
 (not (acl2::enabled-runep '(:definition tinter-d) (acl2::ens state)
                           (w state))))

; Zs-alias-table refuses a function that is not the wrapper of the set.
(acl2::must-fail
 (table zs-alias-table 'tinter$set 'tdiff))
