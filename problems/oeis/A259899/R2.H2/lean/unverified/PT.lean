import Major
namespace HeightSwitch.Bounds
def compute {α : Type} [Add α] [Sub α] [Mul α] [Neg α]
    (nat : ℕ → α) (frac : α → ℕ → α) (z b D T x e i j k : α) : α × α × α :=
  let d := (D + (x * T))
  let v := (z + (b * x))
  let A0 := ((-b) - (frac (z * z) 6))
  let A1 := ((((frac (-((b * (v + z)) + d)) 6) + (frac v 12)) - (frac (v * ((v * v) + (((nat 3) * x) * d))) 15)) + (x * e))
  let B1 := ((frac (-v) 3) + (x * ((frac (nat 1) 12) - (frac (((nat 3) * (v * v)) + (x * d)) 15))))
  let A := (A0 + (x * A1))
  let B := ((-(nat 1)) + (x * B1))
  let P := ((((nat 4) * (z * z)) - ((nat 12) * z)) + (nat 3))
  let E0 := (((((((nat 8) * z) - (nat 12)) * b) + ((nat 4) * D)) + ((nat 14) * z)) - (nat 6))
  let E1 := (((((nat 4) * (b * b)) + ((nat 4) * T)) + ((nat 14) * b)) + (frac (nat 9) 4))
  let E := (E0 + (x * E1))
  let O0 := (((nat 8) * z) - (nat 12))
  let O1 := (((nat 8) * b) + (nat 14))
  let O := (O0 + (x * O1))
  let u := ((x * d) * (B * B))
  let F := ((frac (T + ((d * B1) * (B - (nat 1)))) 2) + ((frac ((d * d) * ((B * B) * (B * B))) 24) * ((nat 1) + (frac (u * i) 30))))
  let G := ((frac (d * (B * B)) 6) * ((nat 1) + (frac (u * j) 20)))
  let H := (A1 + ((frac (A * A) 2) * ((nat 1) + (frac ((x * A) * k) 3))))
  let M := ((E0 + (frac (P * D) 2)) - (D * O0))
  let N := ((((E1 + (frac (E * D) 2)) + ((P + (x * E)) * F)) - (T * O0)) + (d * (((B1 * O) - O1) + ((B * O) * G))))
  let R := ((N + (A0 * (M + (x * N)))) + (H * (P + (x * (M + (x * N))))))
  let U := (x * A)
  (U, u, R)

noncomputable def fdiv (t : ℝ) (n : ℕ) := t/n


end HeightSwitch.Bounds
namespace HeightSwitch.Endpoints
open Real Bounds
noncomputable section

set_option maxHeartbeats 2000000 in
lemma computation {a z b D T x e i j k b' T' : ℝ}
    (hz : Cap a x 3 3 2 z z) (hb : Cap a x 10 10 2 b b')
    (hD : Cap a x 12 12 4 D D) (hT : Cap a x 40 40 4 T T')
    (hx : Cap a x 1 1 0 x 0) (he : Cap a x 100 100 8 e e)
    (hi : Cap a x 3 3 0 i i) (hj : Cap a x 3 3 0 j j) (hk : Cap a x 3 3 0 k k) :
    let t := compute Nat.cast fdiv z b D T x e i j k
    let v := compute Nat.cast fdiv z b' D T' 0 0 0 0 0
    |t.1| ≤ 10^9*a^12*x ∧ |t.2.1| ≤ 10^9*a^12*x ∧
    |v.2.2| ≤ 10^37*a^64 ∧ |t.2.2 - v.2.2| ≤ 10^39*a^64*x := by
  have hd := (hD.add (hx.mul hT))
  have hv := (hz.add (hb.mul hx))
  have hA0 := ((hb.neg).sub ((hz.mul hz).div 6 (by decide)))
  have hA1 := (((((((hb.mul (hv.add hz)).add hd).neg).div 6 (by decide)).add (hv.div 12 (by decide))).sub ((hv.mul ((hv.mul hv).add (((Cap.whole hz.ha hz.hx 3).mul hx).mul hd))).div 15 (by decide))).add (hx.mul he))
  have hB1 := (((hv.neg).div 3 (by decide)).add (hx.mul (((Cap.whole hz.ha hz.hx 1).div 12 (by decide)).sub ((((Cap.whole hz.ha hz.hx 3).mul (hv.mul hv)).add (hx.mul hd)).div 15 (by decide)))))
  have hA := (hA0.add (hx.mul hA1))
  have hB := (((Cap.whole hz.ha hz.hx 1).neg).add (hx.mul hB1))
  have hP := ((((Cap.whole hz.ha hz.hx 4).mul (hz.mul hz)).sub ((Cap.whole hz.ha hz.hx 12).mul hz)).add (Cap.whole hz.ha hz.hx 3))
  have hE0 := (((((((Cap.whole hz.ha hz.hx 8).mul hz).sub (Cap.whole hz.ha hz.hx 12)).mul hb).add ((Cap.whole hz.ha hz.hx 4).mul hD)).add ((Cap.whole hz.ha hz.hx 14).mul hz)).sub (Cap.whole hz.ha hz.hx 6))
  have hE1 := (((((Cap.whole hz.ha hz.hx 4).mul (hb.mul hb)).add ((Cap.whole hz.ha hz.hx 4).mul hT)).add ((Cap.whole hz.ha hz.hx 14).mul hb)).add ((Cap.whole hz.ha hz.hx 9).div 4 (by decide)))
  have hE := (hE0.add (hx.mul hE1))
  have hO0 := (((Cap.whole hz.ha hz.hx 8).mul hz).sub (Cap.whole hz.ha hz.hx 12))
  have hO1 := (((Cap.whole hz.ha hz.hx 8).mul hb).add (Cap.whole hz.ha hz.hx 14))
  have hO := (hO0.add (hx.mul hO1))
  have hu := ((hx.mul hd).mul (hB.mul hB))
  have hF := (((hT.add ((hd.mul hB1).mul (hB.sub (Cap.whole hz.ha hz.hx 1)))).div 2 (by decide)).add ((((hd.mul hd).mul ((hB.mul hB).mul (hB.mul hB))).div 24 (by decide)).mul ((Cap.whole hz.ha hz.hx 1).add ((hu.mul hi).div 30 (by decide)))))
  have hG := (((hd.mul (hB.mul hB)).div 6 (by decide)).mul ((Cap.whole hz.ha hz.hx 1).add ((hu.mul hj).div 20 (by decide))))
  have hH := (hA1.add (((hA.mul hA).div 2 (by decide)).mul ((Cap.whole hz.ha hz.hx 1).add (((hx.mul hA).mul hk).div 3 (by decide)))))
  have hM := ((hE0.add ((hP.mul hD).div 2 (by decide))).sub (hD.mul hO0))
  have hN := ((((hE1.add ((hE.mul hD).div 2 (by decide))).add ((hP.add (hx.mul hE)).mul hF)).sub (hT.mul hO0)).add (hd.mul (((hB1.mul hO).sub hO1).add ((hB.mul hO).mul hG))))
  have hR := ((hN.add (hA0.mul (hM.add (hx.mul hN)))).add (hH.mul (hP.add (hx.mul (hM.add (hx.mul hN))))))
  have hU := (hx.mul hA)
  let t := compute Nat.cast fdiv z b D T x e i j k
  let v := compute Nat.cast fdiv z b' D T' 0 e i j k
  have hu' : Cap a x (10^9) (10^9) 12 t.2.1 v.2.1 :=
    hu.enlarge (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hU' : Cap a x (10^9) (10^9) 12 t.1 v.1 :=
    hU.enlarge (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hR' : Cap a x (10^37) (10^39) 64 t.2.2 v.2.2 :=
    hR.enlarge (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hz1 : v.1 = 0 := by simp [v,compute]
  have hz2 : v.2.1 = 0 := by simp [v,compute]
  have hv0 : (compute Nat.cast fdiv z b' D T' 0 0 0 0 0).2.2 = v.2.2 := by
    simp [v,compute,fdiv]
  dsimp only
  rw [hv0]
  exact ⟨by simpa only [hz1,sub_zero,Nat.cast_pow,Nat.cast_ofNat] using hU'.diff,
    by simpa only [hz2,sub_zero,Nat.cast_pow,Nat.cast_ofNat] using hu'.diff,
    by simpa only [Nat.cast_pow,Nat.cast_ofNat] using hR'.right,
    by simpa only [Nat.cast_pow,Nat.cast_ofNat] using hR'.diff⟩
end
end HeightSwitch.Endpoints
