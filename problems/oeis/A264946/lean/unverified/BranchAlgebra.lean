namespace A264946Proof
noncomputable section
variable {K : Type*} [Field K] [Algebra ℝ K] [CharZero K]
set_option maxHeartbeats 4000000 in
lemma branch_algebra (t f h g k : K)
    (ht : t≠0) (hm1 : t+1≠0) (h2 : 2*t-1≠0) (hp2 : 2*t+1≠0) (hA : 4*t^2+2*t+1≠0) :
    15*t^3*certValue0 t f h g k =
      (6*t^2*(10*t^3-114*t^2+120*t+1))*((1/(1-2*t))*((1/(1-2*t))*f))-
      ((46*t^4-374*t^3+330*t^2+22*t+1)*(1-2*t))*
        ((1/(1+t))*((1/(1+t))*((1-27*(t^2/(1-2*t)^3))*h)))+
      (-15*t^3*(44*t^2-48*t+37))*(1/(1-2*t))*(1/(1+2*t))+
      ((18*t^2*(1-2*t)*(4*t+1)^2*(10*t^3-6*t^2+12*t+1))*(1/(1+2*t))*(1/(1+2*t+4*t^2))^2*g+
      (-3*(1-2*t)*(4*t+1)^2*(96*t^8-1088*t^7-704*t^6-984*t^5-1090*t^4-406*t^3-54*t^2-2*t+1))*(1/(1+2*t))^3*(1/(1+2*t+4*t^2))^2*k) := by
  dsimp [certValue0]
  have hd : 1-t*2≠0 := by intro h; apply h2; linear_combination -h
  have hd0 : 1-2*t≠0 := by simpa [mul_comm] using hd
  have he : 1+t*2≠0 := by convert hp2 using 1 <;> ring
  have he0 : 1+2*t≠0 := by simpa [mul_comm] using he
  have hp : 1+t≠0 := by simpa [add_comm] using hm1
  have h2n : t*2-1≠0 := by simpa [mul_comm] using h2
  have hp2n : t*2+1≠0 := by simpa [mul_comm] using hp2
  have hAn : t*(t*4+2)+1≠0 := by convert hA using 1 <;> ring
  have hA0 : 1+t*2+t^2*4≠0 := by convert hA using 1 <;> ring
  have hA1 : 1+2*t+t^2*4≠0 := by convert hA using 1 <;> ring
  field_simp [ht,hm1,h2,hp2,hA,hd,hd0,he,he0,hp,h2n,hp2n,hAn,hA0,hA1]
  ring
end
end A264946Proof
