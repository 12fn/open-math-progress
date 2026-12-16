import Layer
namespace FourSquareRefinement.Spin
open Point

lemma finiteLayer (k : ℕ) : (Layer k).Finite := by
  let I := Set.Icc (-(rad k)) (rad k)
  have hi : I.Finite := Set.finite_Icc _ _
  have hs := hi.prod (hi.prod (hi.prod (hi.prod hi)))
  let make (v : ℤ × ℤ × ℤ × ℤ × ℤ) : Point := ⟨v.1,v.2.1,v.2.2.1,v.2.2.2.1,v.2.2.2.2⟩
  refine (hs.image make).subset ?_
  intro v hv
  obtain ⟨hq,_,hl⟩ := (layerIff k v).mp hv
  have hx (x : ℤ) (hh : x^2 ≤ rad k) : x ∈ I := by
    change -rad k ≤ x ∧ x ≤ rad k
    constructor <;> nlinarith
  refine ⟨(v.x,v.y,v.z,v.w,v.t),?_,rfl⟩
  unfold Q at hq
  unfold N at hl
  refine ⟨hx _ ?_,hx _ ?_,hx _ ?_,hx _ ?_,hx _ ?_⟩ <;>
    nlinarith [sq_nonneg v.x,sq_nonneg v.y,sq_nonneg v.z,sq_nonneg v.w,
      sq_nonneg (v.x-v.y),sq_nonneg (v.z-v.w)]

theorem layerCriterion {n k : ℕ} (hn : 0 < n) (hl : (n:ℤ) ≤ rad k) :
    Good n ↔ ∃ v ∈ Layer k, v.N=n ∧ 0 ≤ v.x*v.y := by
  constructor
  · intro h
    obtain ⟨v,hq,hxy,he⟩ := pointOfGood h
    exact ⟨v,(layerIff k v).mpr ⟨hq,by omega,by omega⟩,he,hxy⟩
  · rintro ⟨v,hv,he,hxy⟩
    exact ofPoint ((layerIff k v).mp hv).1 hxy he

def JoinNorm (k n : ℕ) :=
  ∃ u ∈ Layer k, ∃ w ∈ Layer k, u.polar w=0 ∧
    (u.comb w 1 1).N=n ∧ 0 ≤ (u.x+w.x)*(u.y+w.y) ∧ 2*u.N ≤ n ∧ 2*w.N ≤ n

theorem joinIff {n k : ℕ} (hl : cutoff < (n:ℤ)) (hu : (n:ℤ) ≤ rad (k+1)) :
    Good n ↔ JoinNorm k n := by
  constructor
  · intro h
    obtain ⟨v,hq,hxy,he⟩ := pointOfGood h
    obtain ⟨u,w,ha,hb,ho,he',hp,hp',hw,hw'⟩ := balancedLarge hq (he.symm ▸ hl)
    rw [radStep] at hu
    refine ⟨u,(layerIff k u).mpr ⟨ha,hp,by omega⟩,w,(layerIff k w).mpr ⟨hb,hw,by omega⟩,
      ho,(congrArg Point.N he').trans he,?_,by omega,by omega⟩
    rw [← he'] at hxy
    simpa [comb] using hxy
  · rintro ⟨u,h₁,w,h₂,ho,he,hxy,_⟩
    apply ofPoint (cone_comb ((layerIff k u).mp h₁).1 ((layerIff k w).mp h₂).1 ho 1 1) _ he
    simpa [comb] using hxy

end FourSquareRefinement.Spin
#print axioms FourSquareRefinement.Spin.joinIff
