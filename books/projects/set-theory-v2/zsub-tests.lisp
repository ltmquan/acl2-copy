; License: A 3-clause BSD license.  See the LICENSE file distributed with ACL2.

(in-package "ZF")

(include-book "base")
(include-book "std/testing/must-fail" :dir :system)

;;; Definitions with a zsub at the top

(defunz tinter (a b)
  (zsub x a (in x b)))

(assert-event (equal (len (acl2::formals 'tinter (w state))) 2))
(assert-event (acl2::getpropc 'tinter$comprehension 'acl2::theorem nil
                              (w state)))
(assert-event (assoc-eq 'tinter$prop (table-alist 'zfc-table (w state))))

; The props of a theorem are found from its functions: tinter$prop here.
(defthmz in-tinter
  (equal (in z (tinter a b))
         (and (in z a) (in z b))))

(assert-event
 (equal (acl2::formula 'in-tinter nil (w state))
        '(implies (if (force (zfc)) (force (tinter$prop)) 'nil)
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
        '(implies (if (force (zfc)) (force (tinter$prop)) 'nil)
                  (equal (tinter u v) (tinter u v)))))

; A new set-builder gets a generated function and its prop.
(defthmz in-zsub-pair
  (equal (in z (zsub x (pair a b) (in x c)))
         (and (or (equal z a) (equal z b))
              (in z c))))

(assert-event
 (let ((hyps (cadr (acl2::formula 'in-zsub-pair nil (w state)))))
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
 (acl2::member-equal '(force (tinter$prop))
                     (acl2::flatten-ands-in-lit
                      (cadr (acl2::formula 'self-tinter-is-identity nil
                                           (w state))))))

; Nested: a set-builder whose set is a set-builder.
(defthmz in-nested-zsub
  (equal (in z (zsub x (zsub y a (in y b)) (not (in x c))))
         (and (in z a) (in z b) (not (in z c)))))

;;; Display

(assert-event
 (let* ((wrld (w state))
        (name (zs-lookup (zs-key :zsub '(a b c) 'x '(pair a b) '(in x c)) nil wrld)))
   (equal (zq-untranslate-preprocess (list name 'p 'q 'x) wrld)
          '(zsub x$ (pair p q) (in x$ x)))))

;;; Errors and the table guard

; The variable of a set-builder must not occur free in its set.
(acl2::must-fail
 (thmz (equal (zsub x (pair x x) (in x c)) 0)))

; Zfc-table refuses an entry that does not name the event zsub-define makes.
(acl2::must-fail
 (table zfc-table 'tinter$prop '(zsub tinter (a b) x a (not (in x b)) nil)))
