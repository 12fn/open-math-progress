import RimArc
namespace OMA.A198014Work
open OMA.S_oeis_a198014

theorem fin56_arc_card {k : ℕ} [NeZero k] (hk : k=5 ∨ k=6) (b : Fin k → Bool)
    (hb : BinaryRimArc b) :
    (Finset.univ.filter (fun i => b i=true)).card=2 ∨
    (Finset.univ.filter (fun i => b i=true)).card=3 := by
  obtain ⟨i,ha | ha⟩ := hb
  · have he : (Finset.univ.filter (fun j => b j=true))={i,i+1} := by
      ext j
      simpa using ha j
    rw [he]
    left
    have hi : i≠i+1 := by
      intro hh
      have h1 : (0:Fin k)=1 := add_left_cancel (show i+0=i+1 by simpa using hh)
      rcases hk with rfl | rfl <;> have hv := congrArg Fin.val h1 <;> norm_num at hv
    simp [hi]
  · have he : (Finset.univ.filter (fun j => b j=true))={i,i+1,i+2} := by
      ext j
      simpa using ha j
    rw [he]
    right
    have h01 : i≠i+1 := by
      intro hh
      have h1 : (0:Fin k)=1 := add_left_cancel (show i+0=i+1 by simpa using hh)
      rcases hk with rfl | rfl <;> have hv := congrArg Fin.val h1 <;> norm_num at hv
    have h02 : i≠i+2 := by
      intro hh
      have h2 : (0:Fin k)=2 := add_left_cancel (show i+0=i+2 by simpa using hh)
      rcases hk with rfl | rfl <;> have hv := congrArg Fin.val h2 <;> norm_num at hv
    have h12 : i+1≠i+2 := by
      intro hh
      have h2 : (1:Fin k)=2 := add_left_cancel hh
      rcases hk with rfl | rfl <;> have hv := congrArg Fin.val h2 <;> norm_num at hv
    simp [h01,h02,h12]

theorem inner_face_rim_card {M : MapData} {n : ℕ}
    (h : IsPatch (boundary n) M) (hn : 0<n) {d : Fin M.size}
    (hi : orbit (face M) d ∈ inside M) (hr : RimEdge M d) :
    ((orbit (face M) d).filter (RimEdge M)).card=2 ∨
    ((orbit (face M) d).filter (RimEdge M)).card=3 := by
  let k := (orbit (face M) d).card
  have hk : k=5 ∨ k=6 := h.2.2.2.2.2.2.2.2.2.1 _ hi
  letI : NeZero k := ⟨by omega⟩
  have hh := fin56_arc_card hk _ (rim_arc_coordinates h hn hi hr rfl hk)
  simp only [decide_eq_true_eq] at hh
  rw [filter_orbit_image,Finset.card_image_of_injective _ (orbit_pow_injective (face M) d)]
  exact hh

end OMA.A198014Work
