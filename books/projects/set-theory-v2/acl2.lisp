; License: A 3-clause BSD license.  See the LICENSE file distributed with ACL2.

(in-package "ZF")

; The finite ramified hierarchy, after Matt Kaufmann's base.lisp: V_n for
; natural n, V_omega (the union of the V_n), and the theorem that every ACL2
; object (acl2p) is in V_omega, under the embedding of base.lisp.  Then
; (acl2), the set of ACL2 objects, the default domain of zify and zify*.

(include-book "zify")

(set-quant-mode t)

;;; V_n and V_omega
(defunz v (n)
  (declare (xargs :guard (natp n)))
  (if (zp n) 0 (powerset (v (1- n)))))

(in-theory (disable (:definition v)))

; Membership in V_omega; its Skolem witness, (v-index x), is an n with x in
; V_n.

(defunz v-omega-p (x)
  (exists n (and (natp n) (in x (v n))))
  :skolem-name v-index)

(defundz v-omega ()
  (union (zimg n (omega) (v n)))
  :gen-in t
  :gen-in-hints (("Goal" :in-theory (disable natp))))

;;; V_n is increasing.

(defthmz subset-v-1-
  (implies (posp n)
           (subset (v (+ -1 n)) (v n)))
  :hints ((skolemize) ("Goal" :in-theory (enable v))))

(defthmz subset-v-monotone
  (implies (and (natp i) (natp j) (<= i j))
           (subset (v i) (v j)))
  :hints (("Goal" :induct (v j))))

(defthmz in-v-monotone
  (implies (and (in x (v i))
                (natp i) (natp j) (<= i j))
           (in x (v j)))
  :hints ((have (subset (v i) (v j)))
          (witness a.4ur x)))

;;; V_omega is closed under pair and union2, hence under the embedding of
;;; ACL2 objects: singleton, cons, n+1 and ztriple.

(defthmz v-pair
  (implies (and (natp k) (in x (v k)) (in y (v k)))
           (in (pair x y) (v (+ 1 k))))
  :hints ((skolemize) ("Goal" :in-theory (enable v))))

(defthmz v-union2
  (implies (and (natp k) (in x (v k)) (in y (v k)))
           (in (union2 x y) (v k)))
  :hints ((skolemize) ("Goal" :in-theory (enable v))
          (witness a.lmq sk0)
          (witness a.dvz sk0)))

(defthmz v-omega-p-pair
  (implies (and (natp i) (natp j) (in x (v i)) (in y (v j)))
           (v-omega-p (pair x y)))
  :hints ((witness n.6jw (+ 1 (max i j)))))

(defthmz v-omega-p-union2
  (implies (and (natp i) (natp j) (in x (v i)) (in y (v j)))
           (v-omega-p (union2 x y)))
  :hints ((witness n.r6m (max i j))))

(defthmz v-omega-pair
  (implies (and (in x (v-omega)) (in y (v-omega)))
           (in (pair x y) (v-omega)))
  :hints ((skolemize)))

(defthmz v-omega-union2
  (implies (and (in x (v-omega)) (in y (v-omega)))
           (in (union2 x y) (v-omega)))
  :hints ((skolemize)))

(defthmz v-omega-0
  (in 0 (v-omega))
  :hints (("Goal" :in-theory (enable v))
          (witness n.hj9 1)))

; From here on, membership in V_omega is proved by the closure rules.

(in-theory (disable v-omega$in))

(defthmz v-omega-singleton
  (implies (in x (v-omega))
           (in (singleton x) (v-omega)))
  :hints (("Goal" :in-theory (enable singleton))))

(defthmz v-omega-cons
  (implies (and (in x (v-omega)) (in y (v-omega)))
           (in (cons x y) (v-omega)))
  :hints (("Goal" :in-theory (enable cons-as-ordered-pair))))

(defthmz v-omega-1+
  (implies (and (natp n) (in n (v-omega)))
           (in (+ 1 n) (v-omega)))
  :hints (("Goal" :in-theory (enable n+1-as-union2))))

(defthmz v-omega-1-
  (implies (and (posp n) (in (+ -1 n) (v-omega)))
           (in n (v-omega)))
  :hints (("Goal" :use (:instance v-omega-1+ (n (+ -1 n))))))

(defthmz v-omega-natp
  (implies (natp n)
           (in n (v-omega)))
  :hints (("Goal" :induct (v n))))

(defthmz v-omega-ztriple
  (implies (and (in y (v-omega)) (in z (v-omega)))
           (in (ztriple y z) (v-omega)))
  :hints (("Goal" :in-theory (enable insert))))

(in-theory (disable ztriple))

;;; Every ACL2 object is in V_omega, kind by kind, as in Matt's base.lisp: an
;;; atom x of a kind k is (k-as-ztriple x), so a lemma puts (k-as-ztriple x)
;;; in V_omega, and the theorem for x follows by the identity rule of k.  The
;;; identity rules are disabled here, so that the ztriple forms stay.

(in-theory (disable negative-int-as-ztriple-identity
                    integer-as-ztriple-identity
                    ratio-as-ztriple-identity
                    rational-as-ztriple-identity
                    complex-as-ztriple-identity
                    character-as-ztriple-identity
                    string-as-ztriple-identity
                    symbol-as-ztriple-identity))

(defthmz v-omega-integer-lemma
  (implies (and (integerp x) (< x 0))
           (in (negative-int-as-ztriple x) (v-omega)))
  :rule-classes nil)

(defthmz v-omega-integer
  (implies (integerp x)
           (in x (v-omega)))
  :hints (("Goal" :use v-omega-integer-lemma
                  :cases ((< x 0))
                  :in-theory (e/d (negative-int-as-ztriple-identity)
                                  (negative-int-as-ztriple)))))

(defthmz v-omega-rational-lemma
  (implies (and (rationalp x) (not (integerp x)))
           (in (ratio-as-ztriple x) (v-omega)))
  :rule-classes nil)

(defthmz v-omega-rational
  (implies (rationalp x)
           (in x (v-omega)))
  :hints (("Goal" :use v-omega-rational-lemma
                  :cases ((integerp x))
                  :in-theory (e/d (ratio-as-ztriple-identity)
                                  (ratio-as-ztriple)))))

(defthmz v-omega-complex-lemma
  (implies (and (complex-rationalp x) (not (rationalp x)))
           (in (complex-as-ztriple x) (v-omega)))
  :rule-classes nil)

(defthmz v-omega-complex
  (implies (complex-rationalp x)
           (in x (v-omega)))
  :hints (("Goal" :use v-omega-complex-lemma
                  :cases ((rationalp x))
                  :in-theory (e/d (complex-as-ztriple-identity)
                                  (complex-as-ztriple)))))

(defthmz v-omega-number
  (implies (acl2-numberp x)
           (in x (v-omega)))
  :hints (("Goal" :cases ((rationalp x)))))

(defthmz v-omega-character-lemma
  (implies (characterp x)
           (in (character-as-ztriple x) (v-omega)))
  :rule-classes nil)

(defthmz v-omega-character
  (implies (characterp x)
           (in x (v-omega)))
  :hints (("Goal" :use v-omega-character-lemma
                  :in-theory (e/d (character-as-ztriple-identity)
                                  (character-as-ztriple)))))

(defthm char-listp0-make-listp0
  (implies (character-listp x)
           (char-listp0 (make-listp0 x))))

(defthmz v-omega-char-listp0
  (implies (char-listp0 x)
           (in x (v-omega))))

(defthmz v-omega-string-lemma
  (implies (stringp x)
           (in (string-as-ztriple x) (v-omega)))
  :rule-classes nil)

(defthmz v-omega-string
  (implies (stringp x)
           (in x (v-omega)))
  :hints (("Goal" :use v-omega-string-lemma
                  :in-theory (e/d (string-as-ztriple-identity)
                                  (string-as-ztriple)))))

(defthmz v-omega-symbol-lemma
  (implies (symbolp x)
           (in (symbol-as-ztriple x) (v-omega)))
  :rule-classes nil)

(defthmz v-omega-symbol
  (implies (symbolp x)
           (in x (v-omega)))
  :hints (("Goal" :use v-omega-symbol-lemma
                  :in-theory (e/d (symbol-as-ztriple-identity)
                                  (symbol-as-ztriple)))))

(defthmz v-omega-atom
  (implies (and (atom x) (not (bad-atom x)))
           (in x (v-omega)))
  :hints (("Goal" :in-theory (enable bad-atom))))

(defun acl2p (x)
  (declare (xargs :guard t))
  (cond ((consp x) (and (acl2p (car x))
                        (acl2p (cdr x))))
        (t (not (bad-atom x)))))

(defthmz v-omega-acl2p
  (implies (acl2p x)
           (in x (v-omega))))

;;; The set of ACL2 objects

(defundz acl2 ()
  (zsub x (v-omega) (acl2p x)))

(defthmz in-acl2
  (equal (in x (acl2))
         (acl2p x))
  :hints (("Goal" :in-theory (enable acl2))))
