import Prefix
namespace OpenMath.A299896.BarHistogram
open BarData
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

private theorem dot_ray (c : Fin 128) (a b : Fin 3) :
    dot (row4 c a) (ray (activeRay c b)) = if a = b then 4 else 0 := by
  have h : ∀ (c : Fin 128) (a b : Fin 3),
      dot (row4 c a) (ray (activeRay c b)) = if a = b then 4 else 0 := by decide +kernel
  exact h c a b

private theorem dot_add' (v p q : Vec) : dot v (p+q) = dot v p + dot v q := by
  simp only [dot, Prod.fst_add, Prod.snd_add]
  ring
private theorem dot_smul' (v p : Vec) (n : ℤ) : dot v (n • p) = n * dot v p := by
  simp [dot]
  ring

private theorem scaled_decode (u : Code)
    (hr : residue u.1 u.2.1.val u.2.2.1.val u.2.2.2.val = true) :
    (4 : ℤ) • decode u = numerator u.1 u.2 := by
  rw [residue_eq] at hr
  change congruentVector (numerator u.1 u.2) = true at hr
  generalize he : numerator u.1 u.2 = v at hr ⊢
  unfold decode
  rw [he]
  rcases v with ⟨x,y,z⟩
  simp [congruentVector] at hr
  simp [Prod.ext_iff]
  omega

private theorem decoded_rows (u : Code)
    (hr : residue u.1 u.2.1.val u.2.2.1.val u.2.2.2.val = true) (j : Fin 3) :
    dot (row4 u.1 j) (decode u) = ((pick u.2 j).val : ℤ) := by
  have h := congrArg (dot (row4 u.1 j)) (scaled_decode u hr)
  simp only [dot_smul', numerator, dot_add', dot_ray] at h
  fin_cases j <;> norm_num [pick, Fin.ext_iff] at h ⊢ <;> omega

def fastIntegralCheck (u : Code) : Bool :=
  residue u.1 u.2.1.val u.2.2.1.val u.2.2.2.val &&
    decide (FastChart.locate (decode u) = u.1)

theorem fastIntegralCheck_eq (u : Code) : fastIntegralCheck u = integralCheck u := by
  apply Bool.eq_iff_iff.mpr
  simp only [fastIntegralCheck, integralCheck, Bool.and_eq_true, decide_eq_true_eq,
    correct_iff]
  constructor
  · rintro ⟨hr,hs⟩
    exact ⟨hr, decoded_rows u hr 0, decoded_rows u hr 1, decoded_rows u hr 2, hs⟩
  · rintro ⟨hr,h0,h1,h2,hs⟩
    exact ⟨hr,hs⟩

def fastLedger (c : Fin 128) : List ℕ :=
  (List.ofFn fun x : Fin 9 => (List.ofFn fun y : Fin 9 =>
    (List.ofFn fun z : Fin 9 =>
      let u : Code := (c,x,y,z)
      if fastIntegralCheck u then [tag u] else []).flatten).flatten).flatten

theorem fastLedger_eq (c : Fin 128) : fastLedger c = ledger c := by
  simp only [fastLedger, ledger, fastIntegralCheck_eq]

end OpenMath.A299896.BarHistogram
