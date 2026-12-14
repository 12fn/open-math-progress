import ResEqual6
namespace FourSquareRefinement.Ratios
open Point Collision
variable {v u w : Point} {p m k j l d b c : ℤ}

theorem span (h : Pair p m k j l d b c v u w)
    (hl : 80*m^2*k^2<p) (x y : ℤ) :
    m*(v.comb u x y).Q=j*(v.comb u x y).N := by
  obtain ⟨hr,hs,_⟩ := rigid h hl
  rw [cone_expand,norm_comb,h.nv,h.nu,h.qv,h.qu,h.dv,h.bv]
  linear_combination p*y^2*hr+p*x*y*hs

theorem uniform {P M : ℕ} (h : MinimalFailure P M) (hp : P.Prime)
    (hl : 10^35≤Real.log P)
    (hv : 0< v.N) (hu : 0< u.N)
    (nv : v.N≤(P:ℤ)*M) (nu : u.N≤(P:ℤ)*M)
    (dv : (P:ℤ) ∣ v.N) (qv : (P:ℤ) ∣ v.Q)
    (tv : v.t^2≤v.N) (tu : u.t^2≤u.N)
    (rel : u=v.comb w c P) (x y : ℤ) :
    v.N*(v.comb u x y).Q=v.Q*(v.comb u x y).N := by
  obtain ⟨m,hm⟩ := dv
  obtain ⟨j,hj⟩ := qv
  have du : (P:ℤ) ∣ u.N := by
    rw [rel,norm_comb,hm]
    use c^2*m+2*c*v.dot w+P*w.N
    ring
  have qu : (P:ℤ) ∣ u.Q := by
    rw [rel,cone_expand,hj]
    use c^2*j+c*v.polar w+P*w.Q
    ring
  obtain ⟨k,hk⟩ := du
  obtain ⟨l,hl'⟩ := qu
  have ht : 0<(P:ℤ) := by exact_mod_cast hp.pos
  have am := pos_of_mul_pos_right (hm ▸ hv : 0<(P:ℤ)*m) ht.le
  have ak := pos_of_mul_pos_right (hk ▸ hu : 0<(P:ℤ)*k) ht.le
  obtain ⟨d,b,e⟩ := of_comb ht am ak hm hk hj hl' tv tu rel
  have mb := le_of_mul_le_mul_left (hm ▸ nv : (P:ℤ)*m≤P*M) ht
  have kb := le_of_mul_le_mul_left (hk ▸ nu : (P:ℤ)*k≤P*M) ht
  have h₁ : 80*m^2*k^2<P := by
    calc
      _ ≤ 80*(M:ℤ)^2*M^2 := by gcongr
      _ = 80*(M:ℤ)^4 := by ring
      _ ≤ 10^100*(M:ℤ)^4 := by gcongr; norm_num
      _ < P := by exact_mod_cast LongSum.fourth h hp hl
  rw [hm,hj,mul_assoc,mul_assoc,span e h₁]

end FourSquareRefinement.Ratios
