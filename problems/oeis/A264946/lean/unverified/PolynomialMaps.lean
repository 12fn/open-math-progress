namespace A264946Proof
variable {K L : Type*} [CommRing K] [CommRing L]
@[simp] lemma map_partialE (f : K →+* L) (x : K) : f (partialE x)=partialE (f x) := by
  simp only [partialE, map_mul, map_add, map_sub, map_pow, map_ofNat, map_one, map_neg]
@[simp] lemma map_partialQ (f : K →+* L) (x : K) : f (partialQ x)=partialQ (f x) := by
  simp only [partialQ, map_mul, map_add, map_sub, map_pow, map_ofNat, map_one, map_neg]
@[simp] lemma map_partialA0 (f : K →+* L) (x : K) : f (partialA0 x)=partialA0 (f x) := by
  simp only [partialA0, map_mul, map_add, map_sub, map_pow, map_ofNat, map_one, map_neg]
@[simp] lemma map_partialA1 (f : K →+* L) (x : K) : f (partialA1 x)=partialA1 (f x) := by
  simp only [partialA1, map_mul, map_add, map_sub, map_pow, map_ofNat, map_one, map_neg]
@[simp] lemma map_partialA2 (f : K →+* L) (x : K) : f (partialA2 x)=partialA2 (f x) := by
  simp only [partialA2, map_mul, map_add, map_sub, map_pow, map_ofNat, map_one, map_neg]
@[simp] lemma map_partialA3 (f : K →+* L) (x : K) : f (partialA3 x)=partialA3 (f x) := by
  simp only [partialA3, map_mul, map_add, map_sub, map_pow, map_ofNat, map_one, map_neg]
@[simp] lemma map_partialB0 (f : K →+* L) (x : K) : f (partialB0 x)=partialB0 (f x) := by
  simp only [partialB0, map_mul, map_add, map_sub, map_pow, map_ofNat, map_one, map_neg]
@[simp] lemma map_partialB1 (f : K →+* L) (x : K) : f (partialB1 x)=partialB1 (f x) := by
  simp only [partialB1, map_mul, map_add, map_sub, map_pow, map_ofNat, map_one, map_neg]
@[simp] lemma map_partialB2 (f : K →+* L) (x : K) : f (partialB2 x)=partialB2 (f x) := by
  simp only [partialB2, map_mul, map_add, map_sub, map_pow, map_ofNat, map_one, map_neg]
@[simp] lemma map_partialB3 (f : K →+* L) (x : K) : f (partialB3 x)=partialB3 (f x) := by
  simp only [partialB3, map_mul, map_add, map_sub, map_pow, map_ofNat, map_one, map_neg]
@[simp] lemma map_finalMultiplier (f : K →+* L) (x : K) : f (finalMultiplier x)=finalMultiplier (f x) := by
  simp only [finalMultiplier, map_mul, map_add, map_sub, map_pow, map_ofNat, map_one, map_neg]
@[simp] lemma map_finalR (f : K →+* L) (x : K) : f (finalR x)=finalR (f x) := by
  simp only [finalR, map_mul, map_add, map_sub, map_pow, map_ofNat, map_one, map_neg]
@[simp] lemma map_finalFA (f : K →+* L) (x : K) : f (finalFA x)=finalFA (f x) := by
  simp only [finalFA, map_mul, map_add, map_sub, map_pow, map_ofNat, map_one, map_neg]
@[simp] lemma map_finalTA (f : K →+* L) (x : K) : f (finalTA x)=finalTA (f x) := by
  simp only [finalTA, map_mul, map_add, map_sub, map_pow, map_ofNat, map_one, map_neg]
@[simp] lemma map_finalFB (f : K →+* L) (x : K) : f (finalFB x)=finalFB (f x) := by
  simp only [finalFB, map_mul, map_add, map_sub, map_pow, map_ofNat, map_one, map_neg]
@[simp] lemma map_betaPolynomial (f : K →+* L) (x : K) : f (betaPolynomial x)=betaPolynomial (f x) := by
  simp only [betaPolynomial, map_mul, map_add, map_sub, map_pow, map_ofNat, map_one, map_neg]
@[simp] lemma map_finalTB (f : K →+* L) (x : K) : f (finalTB x)=finalTB (f x) := by
  simp only [finalTB, betaPolynomial, map_mul, map_add, map_sub, map_pow, map_ofNat, map_one, map_neg]
end A264946Proof
