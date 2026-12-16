import PureII5
namespace FourSquareRefinement.Avoid
open Spin Point Sector
variable {n q : ℕ} {v : Point} {f g : Spin} {k j : ℤ}
variable {x y i r s : ℤ}

lemma choose_wide (hn : v.N=n) (hs : Squarefree n) (hxy : i*x+j*y=1)
    (hq : v.Q=0) (hx : 0<v.x*v.y) (hz : v.z≠0) :
    ∃ f : Spin, f.Contains v ∧ n*|pivot f|<f.c^2 ∧
      ∀ q : ℕ, q.Prime → q%4=1 → ¬obstruction q f x y := by
  obtain ⟨a,b,h⟩ := decompose v hq
  have hr := res_pos hq hx
  obtain ⟨k,hk⟩ := crt_test h hn hs hxy hr
  obtain ⟨u,t,hu,hd,hh⟩ := wide_test x y (changeBasis h k) hx hz _ n hr.ne' (by omega)
  refine ⟨u,⟨t,hu⟩,hd,?_⟩
  intro q hp hq' hb
  have : Fact q.Prime := ⟨hp⟩
  exact hk q hp hq' (hh q (res_div hq' hu hb.1) hb)

lemma smaller_allowed {d e M D : ℤ} (hf : f.Contains v) (hm : pivot f≠0)
    (hx : v.x=d*x) (hy : v.y=d*y) (hM : pivot f=D*M) (hd : d=D*e)
    (he : i*M+j*e=1)
    (ha : ∀ q : ℕ, q.Prime → q%4=1 → ¬obstruction q f x y) :
    allowed (A f) (C f) M.natAbs := by
  have hz := (coords (kernel hf.choose_spec)).1
  have hD : D≠0 := by intro h;rw [h,zero_mul] at hM;exact hm hM
  have hu : M*v.z=e*Sector.left f x y := by
    apply mul_left_cancel₀ hD
    rw [hx,hy,hd,hM,Sector.left] at hz
    unfold Sector.left
    linear_combination hz
  intro q hp hdiv hA hC hq
  have hd' : (q:ℤ) ∣ M := Int.natAbs_dvd_natAbs.mp (by simpa using hdiv)
  apply ha q hp hq
  refine ⟨⟨by rw [hM];exact dvd_mul_of_dvd_right hd' _,hA,hC⟩,hd'.trans ?_⟩
  exact ⟨i*Sector.left f x y+j*v.z,by linear_combination -j*hu-Sector.left f x y*he⟩

end FourSquareRefinement.Avoid
