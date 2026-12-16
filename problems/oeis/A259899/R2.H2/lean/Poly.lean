import Major
import Base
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
