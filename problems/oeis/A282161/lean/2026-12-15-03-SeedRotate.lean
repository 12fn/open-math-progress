import Rotor
namespace A282161.Rotate
open OMA.S_oeis_a282161

lemma lift_pair {t D : ℕ} (hp : Pair t D) {p : ℕ} (h : 0<p) :
    Pair (p*t) (↑(p^2*D:ℕ)) := by
  obtain ⟨a,b,ha,hb,he,hsub⟩ := hp
  refine ⟨(p:ℤ)^2*a,(p:ℤ)^2*b,by positivity,by positivity,?_,?_⟩
  · push_cast;linear_combination (p:ℤ)^4*he
  · push_cast;linear_combination (p:ℤ)^2*hsub

lemma distinct {n t u w v z : ℕ} (hh : Hard n) (hu : ∃ d, Good n t d u w)
    (hv : ∃ d, Good n t d v z) (hne : u≠v) : 1 < a n := by
  obtain ⟨d,hd⟩ := hu
  obtain ⟨d',hd'⟩ := hv
  rw [count_codes hh]
  exact (Set.one_lt_ncard (finite_codes hh)).mpr
    ⟨(t,d,u,w),hd,(t,d',v,z),hd',fun e => hne (congrArg (fun c : Code => c.2.2.1) e)⟩

lemma wide_seed {m p t D u w : ℕ} (hp : p.Prime) (ho : Odd p) (h5 : p≠5)
    (hi : ¬Inert p) (hh : Hard (p^4*m))
    (ht : 0<t) (htd : Pair t D) (hw : 0<w) (hu : 2*D ≤ u)
    (hb : 16*D ≤ 4*u+15*w) (he : 5*t^4+D^2+(u^2+5*w^2)=5*m)
    (hn : ¬p ∣ u^2+5*w^2) : 1 < a (p^4*m) := by
  obtain ⟨H,K,q,l,hrot,hd,hl,hH,hq⟩ := wide_rotor hp ho h5 hi
  obtain ⟨v,z,rfl,he',hz,hv⟩ := rotate hp hd hH hrot hn
  have hpos := hp.pos
  have hl' : 0<l := Nat.pos_of_mul_pos_left (show 0<q*l by rw [hl]; positivity)
  have htd' := lift_pair htd hpos
  have he₁ : 5*(p*t)^4+(p^2*D)^2+((p^2*u)^2+5*(p^2*w)^2)=5*(p^4*m) := by
    linear_combination p^4*he
  have he₂ : (l*(H*u+5*K*w))^2+5*(l*z)^2=(p^2*u)^2+5*(p^2*w)^2 := by
    calc
      _ = l^2*((H*u+5*K*w)^2+5*z^2) := by ring
      _ = (q*l)^2*(u^2+5*w^2) := by rw [he'];ring
      _ = _ := by rw [hl];ring
  apply distinct hh (choose_sign (by positivity) htd' (by positivity) (by
    rw [mul_left_comm]; exact Nat.mul_le_mul_left _ hu) he₁)
    (choose_sign (u:=l*(H*u+5*K*w)) (w:=l*z) (by positivity) htd' (by positivity) ?_ (by rw [he₂,he₁]))
  · intro e
    rw [← hl,mul_comm q,mul_assoc] at e
    exact hv ((Nat.eq_of_mul_eq_mul_left hl' e) ▸ dvd_mul_of_dvd_left hd u)
  · rw [← hl]
    exact le_trans (by apply le_of_eq;ring : 2*(q*l*D )≤l*(2*D*q))
      (Nat.mul_le_mul_left _ (wide_bound hrot hq hu hb))

lemma code191 {p u w : ℕ} (hp : 0<p) (hw : 0<w)
    (hu : 9*p^2 ≤ 2*u) (hm : (u:ℤ)%5=(17*(p:ℤ)^2)%5)
    (he : u^2+5*w^2=(p^2)^2*469) :
    ∃ d : ℤ, Good (p^4*191) (3*p) d u w := by
  refine ⟨-9*(p:ℤ)^2,by positivity,⟨162*(p:ℤ)^2,72*(p:ℤ)^2,by positivity,by positivity,
    by push_cast;ring,by ring⟩,hw,by omega,?_,?_,?_⟩
  · zify at hu;omega
  · nlinarith [show 0 ≤ (u:ℤ) by positivity]
  · rw [shift,he]
    apply Int.natCast_inj.mp
    push_cast [sq_abs]
    ring

lemma special191 {p : ℕ} (hp : p.Prime) (ho : Odd p) (h5 : p≠5) (hi : ¬Inert p)
    (hh : Hard (p^4*191)) (hn : ¬p ∣ 469) : 1 < a (p^4*191) := by
  obtain ⟨h,k,he,-,hd⟩ := rotor hp ho h5 hi
  obtain ⟨h₂,h₃⟩ := twice hp ho he hd
  have hpos := hp.pos
  have base := code191 (p:=p) (u:=17*p^2) (w:=6*p^2) hpos (by positivity) (by omega)
    (by push_cast;rfl) (by ring)
  have he' : (p:ℤ)^2=h^2+5*k^2 := by exact_mod_cast he.symm
  let H := ((h:ℤ)^2-5*k^2).natAbs
  let K := 2*h*k
  change H^2+5*K^2=(p^2)^2 at h₂
  have hle : p^2 ≤ H+3*K := by nlinarith [Nat.zero_le (H*K)]
  have hdiv : p ∣ p^2 := dvd_pow_self _ (by decide)
  by_cases hsign : (5:ℤ)*k^2 ≤ (h:ℤ)^2
  · have hH : (H:ℤ)=(h:ℤ)^2-5*k^2 := by unfold H;omega
    obtain ⟨v,z,rfl,hv,hz,hnd⟩ := rotate (u:=17) (w:=6) hp hdiv h₃ h₂ hn
    refine distinct hh base (code191 hpos hz ?_ ?_ hv) ?_
    · omega
    · change (↑(H*17+5*K*6:ℕ):ℤ)%5=_
      simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,hH,he'];omega
    · exact fun e => hnd (e ▸ dvd_mul_of_dvd_right hdiv 17)
  · have hH : (H:ℤ)=5*(k:ℤ)^2-h^2 := by unfold H;omega
    obtain ⟨v,z,rfl,hv,hz,hnd⟩ := rotate (u:=8) (w:=9) hp hdiv h₃ h₂ hn
    refine distinct hh base (code191 hpos hz ?_ ?_ hv) ?_
    · omega
    · change (↑(H*8+5*K*9:ℕ):ℤ)%5=_
      simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,hH,he'];omega
    · exact fun e => hnd (e ▸ dvd_mul_of_dvd_right hdiv 17)
end A282161.Rotate
