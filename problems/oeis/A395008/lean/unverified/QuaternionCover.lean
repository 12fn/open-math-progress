import QuaternionBase
import QuaternionGroup0
import QuaternionGroup1
import QuaternionGroup2
import QuaternionGroup3

set_option maxRecDepth 10000
set_option maxHeartbeats 0
namespace QuaternionBalance
theorem normalized_balancing (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : 0 ≤ B ∧ B ≤ 1) (hC : 0 ≤ C ∧ C ≤ 1) (hCB : C ≤ B)
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) :
    ∃ i : Fin 144, 11*(span (transform i a b c d x y z).1
      (transform i a b c d x y z).2.1 (transform i a b c d x y z).2.2)^2 ≤
      6*(x^2+y^2+z^2) := by
  by_cases ht : 2*y ≤ x
  ·
    by_cases hh : B ≤ (1/2:ℝ)
    · have hB : 0 ≤ B ∧ B ≤ (1/2:ℝ) := ⟨hB.1,hh⟩
      by_cases hh : C ≤ (1/2:ℝ)
      · have hC : 0 ≤ C ∧ C ≤ (1/2:ℝ) := ⟨hC.1,hh⟩
        by_cases hh : B ≤ (1/4:ℝ)
        · have hB : 0 ≤ B ∧ B ≤ (1/4:ℝ) := ⟨hB.1,hh⟩
          by_cases hh : C ≤ (1/4:ℝ)
          · have hC : 0 ≤ C ∧ C ≤ (1/4:ℝ) := ⟨hC.1,hh⟩
            by_cases hh : B ≤ (1/8:ℝ)
            · have hB : 0 ≤ B ∧ B ≤ (1/8:ℝ) := ⟨hB.1,hh⟩
              by_cases hh : C ≤ (1/8:ℝ)
              · have hC : 0 ≤ C ∧ C ≤ (1/8:ℝ) := ⟨hC.1,hh⟩
                by_cases hh : B ≤ (1/16:ℝ)
                · have hB : 0 ≤ B ∧ B ≤ (1/16:ℝ) := ⟨hB.1,hh⟩
                  by_cases hh : C ≤ (1/16:ℝ)
                  · have hC : 0 ≤ C ∧ C ≤ (1/16:ℝ) := ⟨hC.1,hh⟩
                    by_cases hh : a ≤ (231/250:ℝ)
                    · have ha : (23/25:ℝ) ≤ a ∧ a ≤ (231/250:ℝ) := ⟨ha.1,hh⟩
                      by_cases hh : B ≤ (1/32:ℝ)
                      · have hB : 0 ≤ B ∧ B ≤ (1/32:ℝ) := ⟨hB.1,hh⟩
                        refine ⟨⟨19,by decide⟩,?_⟩
                        simpa only [transform,Q19] using box3 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
                      · have hB : (1/32:ℝ) ≤ B ∧ B ≤ (1/16:ℝ) := ⟨by linarith,hB.2⟩
                        refine ⟨⟨83,by decide⟩,?_⟩
                        simpa only [transform,Q83] using box4 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
                    · have ha : (231/250:ℝ) ≤ a ∧ a ≤ (116/125:ℝ) := ⟨by linarith,ha.2⟩
                      refine ⟨⟨33,by decide⟩,?_⟩
                      simpa only [transform,Q33] using box5 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
                  · have hC : (1/16:ℝ) ≤ C ∧ C ≤ (1/8:ℝ) := ⟨by linarith,hC.2⟩
                    by_cases hh : a ≤ (231/250:ℝ)
                    · have ha : (23/25:ℝ) ≤ a ∧ a ≤ (231/250:ℝ) := ⟨ha.1,hh⟩
                      refine ⟨⟨19,by decide⟩,?_⟩
                      simpa only [transform,Q19] using box6 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
                    · have ha : (231/250:ℝ) ≤ a ∧ a ≤ (116/125:ℝ) := ⟨by linarith,ha.2⟩
                      refine ⟨⟨33,by decide⟩,?_⟩
                      simpa only [transform,Q33] using box7 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
                · have hB : (1/16:ℝ) ≤ B ∧ B ≤ (1/8:ℝ) := ⟨by linarith,hB.2⟩
                  by_cases hh : C ≤ (1/16:ℝ)
                  · have hC : 0 ≤ C ∧ C ≤ (1/16:ℝ) := ⟨hC.1,hh⟩
                    by_cases hh : a ≤ (231/250:ℝ)
                    · have ha : (23/25:ℝ) ≤ a ∧ a ≤ (231/250:ℝ) := ⟨ha.1,hh⟩
                      refine ⟨⟨65,by decide⟩,?_⟩
                      simpa only [transform,Q65] using box8 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
                    · have ha : (231/250:ℝ) ≤ a ∧ a ≤ (116/125:ℝ) := ⟨by linarith,ha.2⟩
                      refine ⟨⟨65,by decide⟩,?_⟩
                      simpa only [transform,Q65] using box9 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
                  · have hC : (1/16:ℝ) ≤ C ∧ C ≤ (1/8:ℝ) := ⟨by linarith,hC.2⟩
                    refine ⟨⟨19,by decide⟩,?_⟩
                    simpa only [transform,Q19] using box10 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
              · have hC : (1/8:ℝ) ≤ C ∧ C ≤ (1/4:ℝ) := ⟨by linarith,hC.2⟩
                refine ⟨⟨33,by decide⟩,?_⟩
                simpa only [transform,Q33] using box11 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
            · have hB : (1/8:ℝ) ≤ B ∧ B ≤ (1/4:ℝ) := ⟨by linarith,hB.2⟩
              by_cases hh : C ≤ (1/8:ℝ)
              · have hC : 0 ≤ C ∧ C ≤ (1/8:ℝ) := ⟨hC.1,hh⟩
                refine ⟨⟨65,by decide⟩,?_⟩
                simpa only [transform,Q65] using box13 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
              · have hC : (1/8:ℝ) ≤ C ∧ C ≤ (1/4:ℝ) := ⟨by linarith,hC.2⟩
                by_cases hh : B ≤ (3/16:ℝ)
                · have hB : (1/8:ℝ) ≤ B ∧ B ≤ (3/16:ℝ) := ⟨hB.1,hh⟩
                  refine ⟨⟨19,by decide⟩,?_⟩
                  simpa only [transform,Q19] using box14 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
                · have hB : (3/16:ℝ) ≤ B ∧ B ≤ (1/4:ℝ) := ⟨by linarith,hB.2⟩
                  refine ⟨⟨33,by decide⟩,?_⟩
                  simpa only [transform,Q33] using box15 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
          · have hC : (1/4:ℝ) ≤ C ∧ C ≤ (1/2:ℝ) := ⟨by linarith,hC.2⟩
            by_cases hh : B ≤ (1/8:ℝ)
            · have hB : 0 ≤ B ∧ B ≤ (1/8:ℝ) := ⟨hB.1,hh⟩
              exfalso
              linarith [hC.1,hB.2,hCB]
            · have hB : (1/8:ℝ) ≤ B ∧ B ≤ (1/4:ℝ) := ⟨by linarith,hB.2⟩
              refine ⟨⟨33,by decide⟩,?_⟩
              simpa only [transform,Q33] using box17 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
        · have hB : (1/4:ℝ) ≤ B ∧ B ≤ (1/2:ℝ) := ⟨by linarith,hB.2⟩
          by_cases hh : C ≤ (1/4:ℝ)
          · have hC : 0 ≤ C ∧ C ≤ (1/4:ℝ) := ⟨hC.1,hh⟩
            by_cases hh : B ≤ (3/8:ℝ)
            · have hB : (1/4:ℝ) ≤ B ∧ B ≤ (3/8:ℝ) := ⟨hB.1,hh⟩
              refine ⟨⟨65,by decide⟩,?_⟩
              simpa only [transform,Q65] using box20 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
            · have hB : (3/8:ℝ) ≤ B ∧ B ≤ (1/2:ℝ) := ⟨by linarith,hB.2⟩
              refine ⟨⟨65,by decide⟩,?_⟩
              simpa only [transform,Q65] using box21 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
          · have hC : (1/4:ℝ) ≤ C ∧ C ≤ (1/2:ℝ) := ⟨by linarith,hC.2⟩
            by_cases hh : B ≤ (3/8:ℝ)
            · have hB : (1/4:ℝ) ≤ B ∧ B ≤ (3/8:ℝ) := ⟨hB.1,hh⟩
              by_cases hh : C ≤ (3/8:ℝ)
              · have hC : (1/4:ℝ) ≤ C ∧ C ≤ (3/8:ℝ) := ⟨hC.1,hh⟩
                refine ⟨⟨19,by decide⟩,?_⟩
                simpa only [transform,Q19] using box24 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
              · have hC : (3/8:ℝ) ≤ C ∧ C ≤ (1/2:ℝ) := ⟨by linarith,hC.2⟩
                refine ⟨⟨65,by decide⟩,?_⟩
                simpa only [transform,Q65] using box25 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
            · have hB : (3/8:ℝ) ≤ B ∧ B ≤ (1/2:ℝ) := ⟨by linarith,hB.2⟩
              by_cases hh : C ≤ (3/8:ℝ)
              · have hC : (1/4:ℝ) ≤ C ∧ C ≤ (3/8:ℝ) := ⟨hC.1,hh⟩
                refine ⟨⟨33,by decide⟩,?_⟩
                simpa only [transform,Q33] using box27 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
              · have hC : (3/8:ℝ) ≤ C ∧ C ≤ (1/2:ℝ) := ⟨by linarith,hC.2⟩
                refine ⟨⟨33,by decide⟩,?_⟩
                simpa only [transform,Q33] using box29 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
      · have hC : (1/2:ℝ) ≤ C ∧ C ≤ 1 := ⟨by linarith,hC.2⟩
        by_cases hh : B ≤ (1/4:ℝ)
        · have hB : 0 ≤ B ∧ B ≤ (1/4:ℝ) := ⟨hB.1,hh⟩
          exfalso
          linarith [hC.1,hB.2,hCB]
        · have hB : (1/4:ℝ) ≤ B ∧ B ≤ (1/2:ℝ) := ⟨by linarith,hB.2⟩
          by_cases hh : C ≤ (3/4:ℝ)
          · have hC : (1/2:ℝ) ≤ C ∧ C ≤ (3/4:ℝ) := ⟨hC.1,hh⟩
            by_cases hh : B ≤ (3/8:ℝ)
            · have hB : (1/4:ℝ) ≤ B ∧ B ≤ (3/8:ℝ) := ⟨hB.1,hh⟩
              exfalso
              linarith [hC.1,hB.2,hCB]
            · have hB : (3/8:ℝ) ≤ B ∧ B ≤ (1/2:ℝ) := ⟨by linarith,hB.2⟩
              by_cases hh : C ≤ (5/8:ℝ)
              · have hC : (1/2:ℝ) ≤ C ∧ C ≤ (5/8:ℝ) := ⟨hC.1,hh⟩
                by_cases hh : B ≤ (7/16:ℝ)
                · have hB : (3/8:ℝ) ≤ B ∧ B ≤ (7/16:ℝ) := ⟨hB.1,hh⟩
                  exfalso
                  linarith [hC.1,hB.2,hCB]
                · have hB : (7/16:ℝ) ≤ B ∧ B ≤ (1/2:ℝ) := ⟨by linarith,hB.2⟩
                  refine ⟨⟨33,by decide⟩,?_⟩
                  simpa only [transform,Q33] using box33 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
              · have hC : (5/8:ℝ) ≤ C ∧ C ≤ (3/4:ℝ) := ⟨by linarith,hC.2⟩
                exfalso
                linarith [hC.1,hB.2,hCB]
          · have hC : (3/4:ℝ) ≤ C ∧ C ≤ 1 := ⟨by linarith,hC.2⟩
            exfalso
            linarith [hC.1,hB.2,hCB]
    · have hB : (1/2:ℝ) ≤ B ∧ B ≤ 1 := ⟨by linarith,hB.2⟩
      by_cases hh : C ≤ (1/2:ℝ)
      · have hC : 0 ≤ C ∧ C ≤ (1/2:ℝ) := ⟨hC.1,hh⟩
        by_cases hh : B ≤ (3/4:ℝ)
        · have hB : (1/2:ℝ) ≤ B ∧ B ≤ (3/4:ℝ) := ⟨hB.1,hh⟩
          by_cases hh : C ≤ (1/4:ℝ)
          · have hC : 0 ≤ C ∧ C ≤ (1/4:ℝ) := ⟨hC.1,hh⟩
            by_cases hh : B ≤ (5/8:ℝ)
            · have hB : (1/2:ℝ) ≤ B ∧ B ≤ (5/8:ℝ) := ⟨hB.1,hh⟩
              refine ⟨⟨65,by decide⟩,?_⟩
              simpa only [transform,Q65] using box36 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
            · have hB : (5/8:ℝ) ≤ B ∧ B ≤ (3/4:ℝ) := ⟨by linarith,hB.2⟩
              refine ⟨⟨65,by decide⟩,?_⟩
              simpa only [transform,Q65] using box37 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
          · have hC : (1/4:ℝ) ≤ C ∧ C ≤ (1/2:ℝ) := ⟨by linarith,hC.2⟩
            by_cases hh : B ≤ (5/8:ℝ)
            · have hB : (1/2:ℝ) ≤ B ∧ B ≤ (5/8:ℝ) := ⟨hB.1,hh⟩
              by_cases hh : C ≤ (3/8:ℝ)
              · have hC : (1/4:ℝ) ≤ C ∧ C ≤ (3/8:ℝ) := ⟨hC.1,hh⟩
                refine ⟨⟨65,by decide⟩,?_⟩
                simpa only [transform,Q65] using box39 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
              · have hC : (3/8:ℝ) ≤ C ∧ C ≤ (1/2:ℝ) := ⟨by linarith,hC.2⟩
                by_cases hh : B ≤ (9/16:ℝ)
                · have hB : (1/2:ℝ) ≤ B ∧ B ≤ (9/16:ℝ) := ⟨hB.1,hh⟩
                  refine ⟨⟨33,by decide⟩,?_⟩
                  simpa only [transform,Q33] using box42 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
                · have hB : (9/16:ℝ) ≤ B ∧ B ≤ (5/8:ℝ) := ⟨by linarith,hB.2⟩
                  refine ⟨⟨65,by decide⟩,?_⟩
                  simpa only [transform,Q65] using box43 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
            · have hB : (5/8:ℝ) ≤ B ∧ B ≤ (3/4:ℝ) := ⟨by linarith,hB.2⟩
              by_cases hh : C ≤ (3/8:ℝ)
              · have hC : (1/4:ℝ) ≤ C ∧ C ≤ (3/8:ℝ) := ⟨hC.1,hh⟩
                refine ⟨⟨65,by decide⟩,?_⟩
                simpa only [transform,Q65] using box46 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
              · have hC : (3/8:ℝ) ≤ C ∧ C ≤ (1/2:ℝ) := ⟨by linarith,hC.2⟩
                by_cases hh : B ≤ (11/16:ℝ)
                · have hB : (5/8:ℝ) ≤ B ∧ B ≤ (11/16:ℝ) := ⟨hB.1,hh⟩
                  refine ⟨⟨65,by decide⟩,?_⟩
                  simpa only [transform,Q65] using box47 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
                · have hB : (11/16:ℝ) ≤ B ∧ B ≤ (3/4:ℝ) := ⟨by linarith,hB.2⟩
                  refine ⟨⟨65,by decide⟩,?_⟩
                  simpa only [transform,Q65] using box48 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
        · have hB : (3/4:ℝ) ≤ B ∧ B ≤ 1 := ⟨by linarith,hB.2⟩
          by_cases hh : C ≤ (1/4:ℝ)
          · have hC : 0 ≤ C ∧ C ≤ (1/4:ℝ) := ⟨hC.1,hh⟩
            by_cases hh : B ≤ (7/8:ℝ)
            · have hB : (3/4:ℝ) ≤ B ∧ B ≤ (7/8:ℝ) := ⟨hB.1,hh⟩
              refine ⟨⟨74,by decide⟩,?_⟩
              simpa only [transform,Q74] using box50 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
            · have hB : (7/8:ℝ) ≤ B ∧ B ≤ 1 := ⟨by linarith,hB.2⟩
              by_cases hh : C ≤ (1/8:ℝ)
              · have hC : 0 ≤ C ∧ C ≤ (1/8:ℝ) := ⟨hC.1,hh⟩
                by_cases hh : B ≤ (15/16:ℝ)
                · have hB : (7/8:ℝ) ≤ B ∧ B ≤ (15/16:ℝ) := ⟨hB.1,hh⟩
                  refine ⟨⟨65,by decide⟩,?_⟩
                  simpa only [transform,Q65] using box53 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
                · have hB : (15/16:ℝ) ≤ B ∧ B ≤ 1 := ⟨by linarith,hB.2⟩
                  refine ⟨⟨74,by decide⟩,?_⟩
                  simpa only [transform,Q74] using box54 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
              · have hC : (1/8:ℝ) ≤ C ∧ C ≤ (1/4:ℝ) := ⟨by linarith,hC.2⟩
                refine ⟨⟨10,by decide⟩,?_⟩
                simpa only [transform,Q10] using box55 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
          · have hC : (1/4:ℝ) ≤ C ∧ C ≤ (1/2:ℝ) := ⟨by linarith,hC.2⟩
            by_cases hh : B ≤ (7/8:ℝ)
            · have hB : (3/4:ℝ) ≤ B ∧ B ≤ (7/8:ℝ) := ⟨hB.1,hh⟩
              by_cases hh : C ≤ (3/8:ℝ)
              · have hC : (1/4:ℝ) ≤ C ∧ C ≤ (3/8:ℝ) := ⟨hC.1,hh⟩
                refine ⟨⟨10,by decide⟩,?_⟩
                simpa only [transform,Q10] using box58 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
              · have hC : (3/8:ℝ) ≤ C ∧ C ≤ (1/2:ℝ) := ⟨by linarith,hC.2⟩
                refine ⟨⟨74,by decide⟩,?_⟩
                simpa only [transform,Q74] using box59 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
            · have hB : (7/8:ℝ) ≤ B ∧ B ≤ 1 := ⟨by linarith,hB.2⟩
              refine ⟨⟨74,by decide⟩,?_⟩
              simpa only [transform,Q74] using box60 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
      · have hC : (1/2:ℝ) ≤ C ∧ C ≤ 1 := ⟨by linarith,hC.2⟩
        by_cases hh : B ≤ (3/4:ℝ)
        · have hB : (1/2:ℝ) ≤ B ∧ B ≤ (3/4:ℝ) := ⟨hB.1,hh⟩
          by_cases hh : C ≤ (3/4:ℝ)
          · have hC : (1/2:ℝ) ≤ C ∧ C ≤ (3/4:ℝ) := ⟨hC.1,hh⟩
            by_cases hh : B ≤ (5/8:ℝ)
            · have hB : (1/2:ℝ) ≤ B ∧ B ≤ (5/8:ℝ) := ⟨hB.1,hh⟩
              by_cases hh : C ≤ (5/8:ℝ)
              · have hC : (1/2:ℝ) ≤ C ∧ C ≤ (5/8:ℝ) := ⟨hC.1,hh⟩
                refine ⟨⟨19,by decide⟩,?_⟩
                simpa only [transform,Q19] using box62 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
              · have hC : (5/8:ℝ) ≤ C ∧ C ≤ (3/4:ℝ) := ⟨by linarith,hC.2⟩
                refine ⟨⟨83,by decide⟩,?_⟩
                simpa only [transform,Q83] using box67 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
            · have hB : (5/8:ℝ) ≤ B ∧ B ≤ (3/4:ℝ) := ⟨by linarith,hB.2⟩
              by_cases hh : C ≤ (5/8:ℝ)
              · have hC : (1/2:ℝ) ≤ C ∧ C ≤ (5/8:ℝ) := ⟨hC.1,hh⟩
                refine ⟨⟨19,by decide⟩,?_⟩
                simpa only [transform,Q19] using box70 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
              · have hC : (5/8:ℝ) ≤ C ∧ C ≤ (3/4:ℝ) := ⟨by linarith,hC.2⟩
                by_cases hh : B ≤ (11/16:ℝ)
                · have hB : (5/8:ℝ) ≤ B ∧ B ≤ (11/16:ℝ) := ⟨hB.1,hh⟩
                  refine ⟨⟨83,by decide⟩,?_⟩
                  simpa only [transform,Q83] using box74 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
                · have hB : (11/16:ℝ) ≤ B ∧ B ≤ (3/4:ℝ) := ⟨by linarith,hB.2⟩
                  by_cases hh : C ≤ (11/16:ℝ)
                  · have hC : (5/8:ℝ) ≤ C ∧ C ≤ (11/16:ℝ) := ⟨hC.1,hh⟩
                    refine ⟨⟨74,by decide⟩,?_⟩
                    simpa only [transform,Q74] using box79 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
                  · have hC : (11/16:ℝ) ≤ C ∧ C ≤ (3/4:ℝ) := ⟨by linarith,hC.2⟩
                    refine ⟨⟨42,by decide⟩,?_⟩
                    simpa only [transform,Q42] using box81 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
          · have hC : (3/4:ℝ) ≤ C ∧ C ≤ 1 := ⟨by linarith,hC.2⟩
            by_cases hh : B ≤ (5/8:ℝ)
            · have hB : (1/2:ℝ) ≤ B ∧ B ≤ (5/8:ℝ) := ⟨hB.1,hh⟩
              exfalso
              linarith [hC.1,hB.2,hCB]
            · have hB : (5/8:ℝ) ≤ B ∧ B ≤ (3/4:ℝ) := ⟨by linarith,hB.2⟩
              by_cases hh : C ≤ (7/8:ℝ)
              · have hC : (3/4:ℝ) ≤ C ∧ C ≤ (7/8:ℝ) := ⟨hC.1,hh⟩
                by_cases hh : B ≤ (11/16:ℝ)
                · have hB : (5/8:ℝ) ≤ B ∧ B ≤ (11/16:ℝ) := ⟨hB.1,hh⟩
                  exfalso
                  linarith [hC.1,hB.2,hCB]
                · have hB : (11/16:ℝ) ≤ B ∧ B ≤ (3/4:ℝ) := ⟨by linarith,hB.2⟩
                  by_cases hh : C ≤ (13/16:ℝ)
                  · have hC : (3/4:ℝ) ≤ C ∧ C ≤ (13/16:ℝ) := ⟨hC.1,hh⟩
                    refine ⟨⟨42,by decide⟩,?_⟩
                    simpa only [transform,Q42] using box85 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
                  · have hC : (13/16:ℝ) ≤ C ∧ C ≤ (7/8:ℝ) := ⟨by linarith,hC.2⟩
                    exfalso
                    linarith [hC.1,hB.2,hCB]
              · have hC : (7/8:ℝ) ≤ C ∧ C ≤ 1 := ⟨by linarith,hC.2⟩
                exfalso
                linarith [hC.1,hB.2,hCB]
        · have hB : (3/4:ℝ) ≤ B ∧ B ≤ 1 := ⟨by linarith,hB.2⟩
          by_cases hh : C ≤ (3/4:ℝ)
          · have hC : (1/2:ℝ) ≤ C ∧ C ≤ (3/4:ℝ) := ⟨hC.1,hh⟩
            by_cases hh : B ≤ (7/8:ℝ)
            · have hB : (3/4:ℝ) ≤ B ∧ B ≤ (7/8:ℝ) := ⟨hB.1,hh⟩
              by_cases hh : C ≤ (5/8:ℝ)
              · have hC : (1/2:ℝ) ≤ C ∧ C ≤ (5/8:ℝ) := ⟨hC.1,hh⟩
                refine ⟨⟨74,by decide⟩,?_⟩
                simpa only [transform,Q74] using box87 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
              · have hC : (5/8:ℝ) ≤ C ∧ C ≤ (3/4:ℝ) := ⟨by linarith,hC.2⟩
                by_cases hh : B ≤ (13/16:ℝ)
                · have hB : (3/4:ℝ) ≤ B ∧ B ≤ (13/16:ℝ) := ⟨hB.1,hh⟩
                  by_cases hh : C ≤ (11/16:ℝ)
                  · have hC : (5/8:ℝ) ≤ C ∧ C ≤ (11/16:ℝ) := ⟨hC.1,hh⟩
                    refine ⟨⟨74,by decide⟩,?_⟩
                    simpa only [transform,Q74] using box91 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
                  · have hC : (11/16:ℝ) ≤ C ∧ C ≤ (3/4:ℝ) := ⟨by linarith,hC.2⟩
                    refine ⟨⟨74,by decide⟩,?_⟩
                    simpa only [transform,Q74] using box93 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
                · have hB : (13/16:ℝ) ≤ B ∧ B ≤ (7/8:ℝ) := ⟨by linarith,hB.2⟩
                  refine ⟨⟨74,by decide⟩,?_⟩
                  simpa only [transform,Q74] using box95 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
            · have hB : (7/8:ℝ) ≤ B ∧ B ≤ 1 := ⟨by linarith,hB.2⟩
              by_cases hh : C ≤ (5/8:ℝ)
              · have hC : (1/2:ℝ) ≤ C ∧ C ≤ (5/8:ℝ) := ⟨hC.1,hh⟩
                refine ⟨⟨74,by decide⟩,?_⟩
                simpa only [transform,Q74] using box98 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
              · have hC : (5/8:ℝ) ≤ C ∧ C ≤ (3/4:ℝ) := ⟨by linarith,hC.2⟩
                by_cases hh : B ≤ (15/16:ℝ)
                · have hB : (7/8:ℝ) ≤ B ∧ B ≤ (15/16:ℝ) := ⟨hB.1,hh⟩
                  refine ⟨⟨74,by decide⟩,?_⟩
                  simpa only [transform,Q74] using box103 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
                · have hB : (15/16:ℝ) ≤ B ∧ B ≤ 1 := ⟨by linarith,hB.2⟩
                  refine ⟨⟨10,by decide⟩,?_⟩
                  simpa only [transform,Q10] using box104 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
          · have hC : (3/4:ℝ) ≤ C ∧ C ≤ 1 := ⟨by linarith,hC.2⟩
            by_cases hh : B ≤ (7/8:ℝ)
            · have hB : (3/4:ℝ) ≤ B ∧ B ≤ (7/8:ℝ) := ⟨hB.1,hh⟩
              by_cases hh : C ≤ (7/8:ℝ)
              · have hC : (3/4:ℝ) ≤ C ∧ C ≤ (7/8:ℝ) := ⟨hC.1,hh⟩
                by_cases hh : B ≤ (13/16:ℝ)
                · have hB : (3/4:ℝ) ≤ B ∧ B ≤ (13/16:ℝ) := ⟨hB.1,hh⟩
                  by_cases hh : C ≤ (13/16:ℝ)
                  · have hC : (3/4:ℝ) ≤ C ∧ C ≤ (13/16:ℝ) := ⟨hC.1,hh⟩
                    by_cases hh : a ≤ (231/250:ℝ)
                    · have ha : (23/25:ℝ) ≤ a ∧ a ≤ (231/250:ℝ) := ⟨ha.1,hh⟩
                      refine ⟨⟨42,by decide⟩,?_⟩
                      simpa only [transform,Q42] using box106 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
                    · have ha : (231/250:ℝ) ≤ a ∧ a ≤ (116/125:ℝ) := ⟨by linarith,ha.2⟩
                      refine ⟨⟨42,by decide⟩,?_⟩
                      simpa only [transform,Q42] using box108 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
                  · have hC : (13/16:ℝ) ≤ C ∧ C ≤ (7/8:ℝ) := ⟨by linarith,hC.2⟩
                    refine ⟨⟨42,by decide⟩,?_⟩
                    simpa only [transform,Q42] using box111 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
                · have hB : (13/16:ℝ) ≤ B ∧ B ≤ (7/8:ℝ) := ⟨by linarith,hB.2⟩
                  by_cases hh : C ≤ (13/16:ℝ)
                  · have hC : (3/4:ℝ) ≤ C ∧ C ≤ (13/16:ℝ) := ⟨hC.1,hh⟩
                    refine ⟨⟨74,by decide⟩,?_⟩
                    simpa only [transform,Q74] using box114 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
                  · have hC : (13/16:ℝ) ≤ C ∧ C ≤ (7/8:ℝ) := ⟨by linarith,hC.2⟩
                    by_cases hh : a ≤ (231/250:ℝ)
                    · have ha : (23/25:ℝ) ≤ a ∧ a ≤ (231/250:ℝ) := ⟨ha.1,hh⟩
                      refine ⟨⟨42,by decide⟩,?_⟩
                      simpa only [transform,Q42] using box117 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
                    · have ha : (231/250:ℝ) ≤ a ∧ a ≤ (116/125:ℝ) := ⟨by linarith,ha.2⟩
                      refine ⟨⟨42,by decide⟩,?_⟩
                      simpa only [transform,Q42] using box120 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
              · have hC : (7/8:ℝ) ≤ C ∧ C ≤ 1 := ⟨by linarith,hC.2⟩
                by_cases hh : B ≤ (13/16:ℝ)
                · have hB : (3/4:ℝ) ≤ B ∧ B ≤ (13/16:ℝ) := ⟨hB.1,hh⟩
                  exfalso
                  linarith [hC.1,hB.2,hCB]
                · have hB : (13/16:ℝ) ≤ B ∧ B ≤ (7/8:ℝ) := ⟨by linarith,hB.2⟩
                  by_cases hh : C ≤ (15/16:ℝ)
                  · have hC : (7/8:ℝ) ≤ C ∧ C ≤ (15/16:ℝ) := ⟨hC.1,hh⟩
                    refine ⟨⟨42,by decide⟩,?_⟩
                    simpa only [transform,Q42] using box124 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
                  · have hC : (15/16:ℝ) ≤ C ∧ C ≤ 1 := ⟨by linarith,hC.2⟩
                    exfalso
                    linarith [hC.1,hB.2,hCB]
            · have hB : (7/8:ℝ) ≤ B ∧ B ≤ 1 := ⟨by linarith,hB.2⟩
              by_cases hh : C ≤ (7/8:ℝ)
              · have hC : (3/4:ℝ) ≤ C ∧ C ≤ (7/8:ℝ) := ⟨hC.1,hh⟩
                by_cases hh : B ≤ (15/16:ℝ)
                · have hB : (7/8:ℝ) ≤ B ∧ B ≤ (15/16:ℝ) := ⟨hB.1,hh⟩
                  by_cases hh : C ≤ (13/16:ℝ)
                  · have hC : (3/4:ℝ) ≤ C ∧ C ≤ (13/16:ℝ) := ⟨hC.1,hh⟩
                    refine ⟨⟨74,by decide⟩,?_⟩
                    simpa only [transform,Q74] using box129 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
                  · have hC : (13/16:ℝ) ≤ C ∧ C ≤ (7/8:ℝ) := ⟨by linarith,hC.2⟩
                    refine ⟨⟨74,by decide⟩,?_⟩
                    simpa only [transform,Q74] using box132 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
                · have hB : (15/16:ℝ) ≤ B ∧ B ≤ 1 := ⟨by linarith,hB.2⟩
                  by_cases hh : C ≤ (13/16:ℝ)
                  · have hC : (3/4:ℝ) ≤ C ∧ C ≤ (13/16:ℝ) := ⟨hC.1,hh⟩
                    refine ⟨⟨74,by decide⟩,?_⟩
                    simpa only [transform,Q74] using box137 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
                  · have hC : (13/16:ℝ) ≤ C ∧ C ≤ (7/8:ℝ) := ⟨by linarith,hC.2⟩
                    by_cases hh : a ≤ (231/250:ℝ)
                    · have ha : (23/25:ℝ) ≤ a ∧ a ≤ (231/250:ℝ) := ⟨ha.1,hh⟩
                      refine ⟨⟨74,by decide⟩,?_⟩
                      simpa only [transform,Q74] using box142 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
                    · have ha : (231/250:ℝ) ≤ a ∧ a ≤ (116/125:ℝ) := ⟨by linarith,ha.2⟩
                      refine ⟨⟨42,by decide⟩,?_⟩
                      simpa only [transform,Q42] using box143 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
              · have hC : (7/8:ℝ) ≤ C ∧ C ≤ 1 := ⟨by linarith,hC.2⟩
                by_cases hh : B ≤ (15/16:ℝ)
                · have hB : (7/8:ℝ) ≤ B ∧ B ≤ (15/16:ℝ) := ⟨hB.1,hh⟩
                  by_cases hh : C ≤ (15/16:ℝ)
                  · have hC : (7/8:ℝ) ≤ C ∧ C ≤ (15/16:ℝ) := ⟨hC.1,hh⟩
                    by_cases hh : a ≤ (231/250:ℝ)
                    · have ha : (23/25:ℝ) ≤ a ∧ a ≤ (231/250:ℝ) := ⟨ha.1,hh⟩
                      refine ⟨⟨42,by decide⟩,?_⟩
                      simpa only [transform,Q42] using box144 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
                    · have ha : (231/250:ℝ) ≤ a ∧ a ≤ (116/125:ℝ) := ⟨by linarith,ha.2⟩
                      refine ⟨⟨42,by decide⟩,?_⟩
                      simpa only [transform,Q42] using box148 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
                  · have hC : (15/16:ℝ) ≤ C ∧ C ≤ 1 := ⟨by linarith,hC.2⟩
                    by_cases hh : a ≤ (231/250:ℝ)
                    · have ha : (23/25:ℝ) ≤ a ∧ a ≤ (231/250:ℝ) := ⟨ha.1,hh⟩
                      refine ⟨⟨42,by decide⟩,?_⟩
                      simpa only [transform,Q42] using box153 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
                    · have ha : (231/250:ℝ) ≤ a ∧ a ≤ (116/125:ℝ) := ⟨by linarith,ha.2⟩
                      refine ⟨⟨74,by decide⟩,?_⟩
                      simpa only [transform,Q74] using box156 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
                · have hB : (15/16:ℝ) ≤ B ∧ B ≤ 1 := ⟨by linarith,hB.2⟩
                  by_cases hh : C ≤ (15/16:ℝ)
                  · have hC : (7/8:ℝ) ≤ C ∧ C ≤ (15/16:ℝ) := ⟨hC.1,hh⟩
                    by_cases hh : a ≤ (231/250:ℝ)
                    · have ha : (23/25:ℝ) ≤ a ∧ a ≤ (231/250:ℝ) := ⟨ha.1,hh⟩
                      refine ⟨⟨74,by decide⟩,?_⟩
                      simpa only [transform,Q74] using box159 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
                    · have ha : (231/250:ℝ) ≤ a ∧ a ≤ (116/125:ℝ) := ⟨by linarith,ha.2⟩
                      refine ⟨⟨42,by decide⟩,?_⟩
                      simpa only [transform,Q42] using box162 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
                  · have hC : (15/16:ℝ) ≤ C ∧ C ≤ 1 := ⟨by linarith,hC.2⟩
                    by_cases hh : a ≤ (231/250:ℝ)
                    · have ha : (23/25:ℝ) ≤ a ∧ a ≤ (231/250:ℝ) := ⟨ha.1,hh⟩
                      by_cases hh : B ≤ (31/32:ℝ)
                      · have hB : (15/16:ℝ) ≤ B ∧ B ≤ (31/32:ℝ) := ⟨hB.1,hh⟩
                        refine ⟨⟨42,by decide⟩,?_⟩
                        simpa only [transform,Q42] using box167 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
                      · have hB : (31/32:ℝ) ≤ B ∧ B ≤ 1 := ⟨by linarith,hB.2⟩
                        refine ⟨⟨42,by decide⟩,?_⟩
                        simpa only [transform,Q42] using box170 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
                    · have ha : (231/250:ℝ) ≤ a ∧ a ≤ (116/125:ℝ) := ⟨by linarith,ha.2⟩
                      by_cases hh : B ≤ (31/32:ℝ)
                      · have hB : (15/16:ℝ) ≤ B ∧ B ≤ (31/32:ℝ) := ⟨hB.1,hh⟩
                        refine ⟨⟨10,by decide⟩,?_⟩
                        simpa only [transform,Q10] using box173 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
                      · have hB : (31/32:ℝ) ≤ B ∧ B ≤ 1 := ⟨by linarith,hB.2⟩
                        refine ⟨⟨10,by decide⟩,?_⟩
                        simpa only [transform,Q10] using box178 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
  by_cases ht : x ≤ 2*z
  ·
    refine ⟨⟨96,by decide⟩,?_⟩
    simpa only [transform,Q96] using box0 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
  by_cases ht : x ≤ 2*(y-z)
  ·
    by_cases hh : B ≤ (1/2:ℝ)
    · have hB : 0 ≤ B ∧ B ≤ (1/2:ℝ) := ⟨hB.1,hh⟩
      by_cases hh : C ≤ (1/2:ℝ)
      · have hC : 0 ≤ C ∧ C ≤ (1/2:ℝ) := ⟨hC.1,hh⟩
        by_cases hh : B ≤ (1/4:ℝ)
        · have hB : 0 ≤ B ∧ B ≤ (1/4:ℝ) := ⟨hB.1,hh⟩
          refine ⟨⟨80,by decide⟩,?_⟩
          simpa only [transform,Q80] using box1 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
        · have hB : (1/4:ℝ) ≤ B ∧ B ≤ (1/2:ℝ) := ⟨by linarith,hB.2⟩
          by_cases hh : C ≤ (1/4:ℝ)
          · have hC : 0 ≤ C ∧ C ≤ (1/4:ℝ) := ⟨hC.1,hh⟩
            refine ⟨⟨10,by decide⟩,?_⟩
            simpa only [transform,Q10] using box18 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
          · have hC : (1/4:ℝ) ≤ C ∧ C ≤ (1/2:ℝ) := ⟨by linarith,hC.2⟩
            by_cases hh : B ≤ (3/8:ℝ)
            · have hB : (1/4:ℝ) ≤ B ∧ B ≤ (3/8:ℝ) := ⟨hB.1,hh⟩
              refine ⟨⟨11,by decide⟩,?_⟩
              simpa only [transform,Q11] using box22 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
            · have hB : (3/8:ℝ) ≤ B ∧ B ≤ (1/2:ℝ) := ⟨by linarith,hB.2⟩
              refine ⟨⟨51,by decide⟩,?_⟩
              simpa only [transform,Q51] using box26 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
      · have hC : (1/2:ℝ) ≤ C ∧ C ≤ 1 := ⟨by linarith,hC.2⟩
        by_cases hh : B ≤ (1/4:ℝ)
        · have hB : 0 ≤ B ∧ B ≤ (1/4:ℝ) := ⟨hB.1,hh⟩
          exfalso
          linarith [hC.1,hB.2,hCB]
        · have hB : (1/4:ℝ) ≤ B ∧ B ≤ (1/2:ℝ) := ⟨by linarith,hB.2⟩
          by_cases hh : C ≤ (3/4:ℝ)
          · have hC : (1/2:ℝ) ≤ C ∧ C ≤ (3/4:ℝ) := ⟨hC.1,hh⟩
            by_cases hh : B ≤ (3/8:ℝ)
            · have hB : (1/4:ℝ) ≤ B ∧ B ≤ (3/8:ℝ) := ⟨hB.1,hh⟩
              exfalso
              linarith [hC.1,hB.2,hCB]
            · have hB : (3/8:ℝ) ≤ B ∧ B ≤ (1/2:ℝ) := ⟨by linarith,hB.2⟩
              refine ⟨⟨11,by decide⟩,?_⟩
              simpa only [transform,Q11] using box31 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
          · have hC : (3/4:ℝ) ≤ C ∧ C ≤ 1 := ⟨by linarith,hC.2⟩
            exfalso
            linarith [hC.1,hB.2,hCB]
    · have hB : (1/2:ℝ) ≤ B ∧ B ≤ 1 := ⟨by linarith,hB.2⟩
      by_cases hh : C ≤ (1/2:ℝ)
      · have hC : 0 ≤ C ∧ C ≤ (1/2:ℝ) := ⟨hC.1,hh⟩
        by_cases hh : B ≤ (3/4:ℝ)
        · have hB : (1/2:ℝ) ≤ B ∧ B ≤ (3/4:ℝ) := ⟨hB.1,hh⟩
          by_cases hh : C ≤ (1/4:ℝ)
          · have hC : 0 ≤ C ∧ C ≤ (1/4:ℝ) := ⟨hC.1,hh⟩
            refine ⟨⟨19,by decide⟩,?_⟩
            simpa only [transform,Q19] using box34 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
          · have hC : (1/4:ℝ) ≤ C ∧ C ≤ (1/2:ℝ) := ⟨by linarith,hC.2⟩
            by_cases hh : B ≤ (5/8:ℝ)
            · have hB : (1/2:ℝ) ≤ B ∧ B ≤ (5/8:ℝ) := ⟨hB.1,hh⟩
              refine ⟨⟨51,by decide⟩,?_⟩
              simpa only [transform,Q51] using box38 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
            · have hB : (5/8:ℝ) ≤ B ∧ B ≤ (3/4:ℝ) := ⟨by linarith,hB.2⟩
              refine ⟨⟨19,by decide⟩,?_⟩
              simpa only [transform,Q19] using box44 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
        · have hB : (3/4:ℝ) ≤ B ∧ B ≤ 1 := ⟨by linarith,hB.2⟩
          by_cases hh : C ≤ (1/4:ℝ)
          · have hC : 0 ≤ C ∧ C ≤ (1/4:ℝ) := ⟨hC.1,hh⟩
            refine ⟨⟨19,by decide⟩,?_⟩
            simpa only [transform,Q19] using box49 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
          · have hC : (1/4:ℝ) ≤ C ∧ C ≤ (1/2:ℝ) := ⟨by linarith,hC.2⟩
            refine ⟨⟨19,by decide⟩,?_⟩
            simpa only [transform,Q19] using box56 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
      · have hC : (1/2:ℝ) ≤ C ∧ C ≤ 1 := ⟨by linarith,hC.2⟩
        by_cases hh : B ≤ (3/4:ℝ)
        · have hB : (1/2:ℝ) ≤ B ∧ B ≤ (3/4:ℝ) := ⟨hB.1,hh⟩
          by_cases hh : C ≤ (3/4:ℝ)
          · have hC : (1/2:ℝ) ≤ C ∧ C ≤ (3/4:ℝ) := ⟨hC.1,hh⟩
            by_cases hh : B ≤ (5/8:ℝ)
            · have hB : (1/2:ℝ) ≤ B ∧ B ≤ (5/8:ℝ) := ⟨hB.1,hh⟩
              by_cases hh : C ≤ (5/8:ℝ)
              · have hC : (1/2:ℝ) ≤ C ∧ C ≤ (5/8:ℝ) := ⟨hC.1,hh⟩
                refine ⟨⟨11,by decide⟩,?_⟩
                simpa only [transform,Q11] using box63 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
              · have hC : (5/8:ℝ) ≤ C ∧ C ≤ (3/4:ℝ) := ⟨by linarith,hC.2⟩
                refine ⟨⟨11,by decide⟩,?_⟩
                simpa only [transform,Q11] using box68 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
            · have hB : (5/8:ℝ) ≤ B ∧ B ≤ (3/4:ℝ) := ⟨by linarith,hB.2⟩
              by_cases hh : C ≤ (5/8:ℝ)
              · have hC : (1/2:ℝ) ≤ C ∧ C ≤ (5/8:ℝ) := ⟨hC.1,hh⟩
                refine ⟨⟨51,by decide⟩,?_⟩
                simpa only [transform,Q51] using box71 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
              · have hC : (5/8:ℝ) ≤ C ∧ C ≤ (3/4:ℝ) := ⟨by linarith,hC.2⟩
                by_cases hh : B ≤ (11/16:ℝ)
                · have hB : (5/8:ℝ) ≤ B ∧ B ≤ (11/16:ℝ) := ⟨hB.1,hh⟩
                  refine ⟨⟨11,by decide⟩,?_⟩
                  simpa only [transform,Q11] using box75 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
                · have hB : (11/16:ℝ) ≤ B ∧ B ≤ (3/4:ℝ) := ⟨by linarith,hB.2⟩
                  refine ⟨⟨51,by decide⟩,?_⟩
                  simpa only [transform,Q51] using box78 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
          · have hC : (3/4:ℝ) ≤ C ∧ C ≤ 1 := ⟨by linarith,hC.2⟩
            by_cases hh : B ≤ (5/8:ℝ)
            · have hB : (1/2:ℝ) ≤ B ∧ B ≤ (5/8:ℝ) := ⟨hB.1,hh⟩
              exfalso
              linarith [hC.1,hB.2,hCB]
            · have hB : (5/8:ℝ) ≤ B ∧ B ≤ (3/4:ℝ) := ⟨by linarith,hB.2⟩
              by_cases hh : C ≤ (7/8:ℝ)
              · have hC : (3/4:ℝ) ≤ C ∧ C ≤ (7/8:ℝ) := ⟨hC.1,hh⟩
                by_cases hh : B ≤ (11/16:ℝ)
                · have hB : (5/8:ℝ) ≤ B ∧ B ≤ (11/16:ℝ) := ⟨hB.1,hh⟩
                  exfalso
                  linarith [hC.1,hB.2,hCB]
                · have hB : (11/16:ℝ) ≤ B ∧ B ≤ (3/4:ℝ) := ⟨by linarith,hB.2⟩
                  refine ⟨⟨11,by decide⟩,?_⟩
                  simpa only [transform,Q11] using box84 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
              · have hC : (7/8:ℝ) ≤ C ∧ C ≤ 1 := ⟨by linarith,hC.2⟩
                exfalso
                linarith [hC.1,hB.2,hCB]
        · have hB : (3/4:ℝ) ≤ B ∧ B ≤ 1 := ⟨by linarith,hB.2⟩
          by_cases hh : C ≤ (3/4:ℝ)
          · have hC : (1/2:ℝ) ≤ C ∧ C ≤ (3/4:ℝ) := ⟨hC.1,hh⟩
            by_cases hh : B ≤ (7/8:ℝ)
            · have hB : (3/4:ℝ) ≤ B ∧ B ≤ (7/8:ℝ) := ⟨hB.1,hh⟩
              by_cases hh : C ≤ (5/8:ℝ)
              · have hC : (1/2:ℝ) ≤ C ∧ C ≤ (5/8:ℝ) := ⟨hC.1,hh⟩
                refine ⟨⟨19,by decide⟩,?_⟩
                simpa only [transform,Q19] using box88 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
              · have hC : (5/8:ℝ) ≤ C ∧ C ≤ (3/4:ℝ) := ⟨by linarith,hC.2⟩
                by_cases hh : B ≤ (13/16:ℝ)
                · have hB : (3/4:ℝ) ≤ B ∧ B ≤ (13/16:ℝ) := ⟨hB.1,hh⟩
                  refine ⟨⟨51,by decide⟩,?_⟩
                  simpa only [transform,Q51] using box90 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
                · have hB : (13/16:ℝ) ≤ B ∧ B ≤ (7/8:ℝ) := ⟨by linarith,hB.2⟩
                  refine ⟨⟨19,by decide⟩,?_⟩
                  simpa only [transform,Q19] using box96 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
            · have hB : (7/8:ℝ) ≤ B ∧ B ≤ 1 := ⟨by linarith,hB.2⟩
              by_cases hh : C ≤ (5/8:ℝ)
              · have hC : (1/2:ℝ) ≤ C ∧ C ≤ (5/8:ℝ) := ⟨hC.1,hh⟩
                refine ⟨⟨19,by decide⟩,?_⟩
                simpa only [transform,Q19] using box99 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
              · have hC : (5/8:ℝ) ≤ C ∧ C ≤ (3/4:ℝ) := ⟨by linarith,hC.2⟩
                refine ⟨⟨51,by decide⟩,?_⟩
                simpa only [transform,Q51] using box101 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
          · have hC : (3/4:ℝ) ≤ C ∧ C ≤ 1 := ⟨by linarith,hC.2⟩
            by_cases hh : B ≤ (7/8:ℝ)
            · have hB : (3/4:ℝ) ≤ B ∧ B ≤ (7/8:ℝ) := ⟨hB.1,hh⟩
              by_cases hh : C ≤ (7/8:ℝ)
              · have hC : (3/4:ℝ) ≤ C ∧ C ≤ (7/8:ℝ) := ⟨hC.1,hh⟩
                by_cases hh : B ≤ (13/16:ℝ)
                · have hB : (3/4:ℝ) ≤ B ∧ B ≤ (13/16:ℝ) := ⟨hB.1,hh⟩
                  by_cases hh : C ≤ (13/16:ℝ)
                  · have hC : (3/4:ℝ) ≤ C ∧ C ≤ (13/16:ℝ) := ⟨hC.1,hh⟩
                    refine ⟨⟨11,by decide⟩,?_⟩
                    simpa only [transform,Q11] using box105 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
                  · have hC : (13/16:ℝ) ≤ C ∧ C ≤ (7/8:ℝ) := ⟨by linarith,hC.2⟩
                    refine ⟨⟨11,by decide⟩,?_⟩
                    simpa only [transform,Q11] using box112 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
                · have hB : (13/16:ℝ) ≤ B ∧ B ≤ (7/8:ℝ) := ⟨by linarith,hB.2⟩
                  by_cases hh : C ≤ (13/16:ℝ)
                  · have hC : (3/4:ℝ) ≤ C ∧ C ≤ (13/16:ℝ) := ⟨hC.1,hh⟩
                    refine ⟨⟨51,by decide⟩,?_⟩
                    simpa only [transform,Q51] using box115 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
                  · have hC : (13/16:ℝ) ≤ C ∧ C ≤ (7/8:ℝ) := ⟨by linarith,hC.2⟩
                    by_cases hh : a ≤ (231/250:ℝ)
                    · have ha : (23/25:ℝ) ≤ a ∧ a ≤ (231/250:ℝ) := ⟨ha.1,hh⟩
                      refine ⟨⟨11,by decide⟩,?_⟩
                      simpa only [transform,Q11] using box118 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
                    · have ha : (231/250:ℝ) ≤ a ∧ a ≤ (116/125:ℝ) := ⟨by linarith,ha.2⟩
                      refine ⟨⟨11,by decide⟩,?_⟩
                      simpa only [transform,Q11] using box121 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
              · have hC : (7/8:ℝ) ≤ C ∧ C ≤ 1 := ⟨by linarith,hC.2⟩
                by_cases hh : B ≤ (13/16:ℝ)
                · have hB : (3/4:ℝ) ≤ B ∧ B ≤ (13/16:ℝ) := ⟨hB.1,hh⟩
                  exfalso
                  linarith [hC.1,hB.2,hCB]
                · have hB : (13/16:ℝ) ≤ B ∧ B ≤ (7/8:ℝ) := ⟨by linarith,hB.2⟩
                  by_cases hh : C ≤ (15/16:ℝ)
                  · have hC : (7/8:ℝ) ≤ C ∧ C ≤ (15/16:ℝ) := ⟨hC.1,hh⟩
                    by_cases hh : a ≤ (231/250:ℝ)
                    · have ha : (23/25:ℝ) ≤ a ∧ a ≤ (231/250:ℝ) := ⟨ha.1,hh⟩
                      refine ⟨⟨11,by decide⟩,?_⟩
                      simpa only [transform,Q11] using box125 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
                    · have ha : (231/250:ℝ) ≤ a ∧ a ≤ (116/125:ℝ) := ⟨by linarith,ha.2⟩
                      refine ⟨⟨11,by decide⟩,?_⟩
                      simpa only [transform,Q11] using box127 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
                  · have hC : (15/16:ℝ) ≤ C ∧ C ≤ 1 := ⟨by linarith,hC.2⟩
                    exfalso
                    linarith [hC.1,hB.2,hCB]
            · have hB : (7/8:ℝ) ≤ B ∧ B ≤ 1 := ⟨by linarith,hB.2⟩
              by_cases hh : C ≤ (7/8:ℝ)
              · have hC : (3/4:ℝ) ≤ C ∧ C ≤ (7/8:ℝ) := ⟨hC.1,hh⟩
                by_cases hh : B ≤ (15/16:ℝ)
                · have hB : (7/8:ℝ) ≤ B ∧ B ≤ (15/16:ℝ) := ⟨hB.1,hh⟩
                  by_cases hh : C ≤ (13/16:ℝ)
                  · have hC : (3/4:ℝ) ≤ C ∧ C ≤ (13/16:ℝ) := ⟨hC.1,hh⟩
                    refine ⟨⟨19,by decide⟩,?_⟩
                    simpa only [transform,Q19] using box130 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
                  · have hC : (13/16:ℝ) ≤ C ∧ C ≤ (7/8:ℝ) := ⟨by linarith,hC.2⟩
                    by_cases hh : a ≤ (231/250:ℝ)
                    · have ha : (23/25:ℝ) ≤ a ∧ a ≤ (231/250:ℝ) := ⟨ha.1,hh⟩
                      refine ⟨⟨19,by decide⟩,?_⟩
                      simpa only [transform,Q19] using box133 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
                    · have ha : (231/250:ℝ) ≤ a ∧ a ≤ (116/125:ℝ) := ⟨by linarith,ha.2⟩
                      refine ⟨⟨19,by decide⟩,?_⟩
                      simpa only [transform,Q19] using box135 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
                · have hB : (15/16:ℝ) ≤ B ∧ B ≤ 1 := ⟨by linarith,hB.2⟩
                  by_cases hh : C ≤ (13/16:ℝ)
                  · have hC : (3/4:ℝ) ≤ C ∧ C ≤ (13/16:ℝ) := ⟨hC.1,hh⟩
                    refine ⟨⟨19,by decide⟩,?_⟩
                    simpa only [transform,Q19] using box138 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
                  · have hC : (13/16:ℝ) ≤ C ∧ C ≤ (7/8:ℝ) := ⟨by linarith,hC.2⟩
                    refine ⟨⟨19,by decide⟩,?_⟩
                    simpa only [transform,Q19] using box140 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
              · have hC : (7/8:ℝ) ≤ C ∧ C ≤ 1 := ⟨by linarith,hC.2⟩
                by_cases hh : B ≤ (15/16:ℝ)
                · have hB : (7/8:ℝ) ≤ B ∧ B ≤ (15/16:ℝ) := ⟨hB.1,hh⟩
                  by_cases hh : C ≤ (15/16:ℝ)
                  · have hC : (7/8:ℝ) ≤ C ∧ C ≤ (15/16:ℝ) := ⟨hC.1,hh⟩
                    by_cases hh : a ≤ (231/250:ℝ)
                    · have ha : (23/25:ℝ) ≤ a ∧ a ≤ (231/250:ℝ) := ⟨ha.1,hh⟩
                      refine ⟨⟨11,by decide⟩,?_⟩
                      simpa only [transform,Q11] using box145 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
                    · have ha : (231/250:ℝ) ≤ a ∧ a ≤ (116/125:ℝ) := ⟨by linarith,ha.2⟩
                      by_cases hh : B ≤ (29/32:ℝ)
                      · have hB : (7/8:ℝ) ≤ B ∧ B ≤ (29/32:ℝ) := ⟨hB.1,hh⟩
                        refine ⟨⟨11,by decide⟩,?_⟩
                        simpa only [transform,Q11] using box149 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
                      · have hB : (29/32:ℝ) ≤ B ∧ B ≤ (15/16:ℝ) := ⟨by linarith,hB.2⟩
                        refine ⟨⟨51,by decide⟩,?_⟩
                        simpa only [transform,Q51] using box151 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
                  · have hC : (15/16:ℝ) ≤ C ∧ C ≤ 1 := ⟨by linarith,hC.2⟩
                    by_cases hh : a ≤ (231/250:ℝ)
                    · have ha : (23/25:ℝ) ≤ a ∧ a ≤ (231/250:ℝ) := ⟨ha.1,hh⟩
                      refine ⟨⟨11,by decide⟩,?_⟩
                      simpa only [transform,Q11] using box154 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
                    · have ha : (231/250:ℝ) ≤ a ∧ a ≤ (116/125:ℝ) := ⟨by linarith,ha.2⟩
                      by_cases hh : B ≤ (29/32:ℝ)
                      · have hB : (7/8:ℝ) ≤ B ∧ B ≤ (29/32:ℝ) := ⟨hB.1,hh⟩
                        exfalso
                        linarith [hC.1,hB.2,hCB]
                      · have hB : (29/32:ℝ) ≤ B ∧ B ≤ (15/16:ℝ) := ⟨by linarith,hB.2⟩
                        refine ⟨⟨11,by decide⟩,?_⟩
                        simpa only [transform,Q11] using box157 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
                · have hB : (15/16:ℝ) ≤ B ∧ B ≤ 1 := ⟨by linarith,hB.2⟩
                  by_cases hh : C ≤ (15/16:ℝ)
                  · have hC : (7/8:ℝ) ≤ C ∧ C ≤ (15/16:ℝ) := ⟨hC.1,hh⟩
                    by_cases hh : a ≤ (231/250:ℝ)
                    · have ha : (23/25:ℝ) ≤ a ∧ a ≤ (231/250:ℝ) := ⟨ha.1,hh⟩
                      refine ⟨⟨19,by decide⟩,?_⟩
                      simpa only [transform,Q19] using box160 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
                    · have ha : (231/250:ℝ) ≤ a ∧ a ≤ (116/125:ℝ) := ⟨by linarith,ha.2⟩
                      by_cases hh : B ≤ (31/32:ℝ)
                      · have hB : (15/16:ℝ) ≤ B ∧ B ≤ (31/32:ℝ) := ⟨hB.1,hh⟩
                        refine ⟨⟨19,by decide⟩,?_⟩
                        simpa only [transform,Q19] using box163 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
                      · have hB : (31/32:ℝ) ≤ B ∧ B ≤ 1 := ⟨by linarith,hB.2⟩
                        refine ⟨⟨19,by decide⟩,?_⟩
                        simpa only [transform,Q19] using box165 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
                  · have hC : (15/16:ℝ) ≤ C ∧ C ≤ 1 := ⟨by linarith,hC.2⟩
                    by_cases hh : a ≤ (231/250:ℝ)
                    · have ha : (23/25:ℝ) ≤ a ∧ a ≤ (231/250:ℝ) := ⟨ha.1,hh⟩
                      by_cases hh : B ≤ (31/32:ℝ)
                      · have hB : (15/16:ℝ) ≤ B ∧ B ≤ (31/32:ℝ) := ⟨hB.1,hh⟩
                        refine ⟨⟨11,by decide⟩,?_⟩
                        simpa only [transform,Q11] using box168 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
                      · have hB : (31/32:ℝ) ≤ B ∧ B ≤ 1 := ⟨by linarith,hB.2⟩
                        refine ⟨⟨19,by decide⟩,?_⟩
                        simpa only [transform,Q19] using box171 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
                    · have ha : (231/250:ℝ) ≤ a ∧ a ≤ (116/125:ℝ) := ⟨by linarith,ha.2⟩
                      by_cases hh : B ≤ (31/32:ℝ)
                      · have hB : (15/16:ℝ) ≤ B ∧ B ≤ (31/32:ℝ) := ⟨hB.1,hh⟩
                        by_cases hh : C ≤ (31/32:ℝ)
                        · have hC : (15/16:ℝ) ≤ C ∧ C ≤ (31/32:ℝ) := ⟨hC.1,hh⟩
                          refine ⟨⟨11,by decide⟩,?_⟩
                          simpa only [transform,Q11] using box174 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
                        · have hC : (31/32:ℝ) ≤ C ∧ C ≤ 1 := ⟨by linarith,hC.2⟩
                          refine ⟨⟨11,by decide⟩,?_⟩
                          simpa only [transform,Q11] using box176 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
                      · have hB : (31/32:ℝ) ≤ B ∧ B ≤ 1 := ⟨by linarith,hB.2⟩
                        by_cases hh : C ≤ (31/32:ℝ)
                        · have hC : (15/16:ℝ) ≤ C ∧ C ≤ (31/32:ℝ) := ⟨hC.1,hh⟩
                          refine ⟨⟨19,by decide⟩,?_⟩
                          simpa only [transform,Q19] using box179 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
                        · have hC : (31/32:ℝ) ≤ C ∧ C ≤ 1 := ⟨by linarith,hC.2⟩
                          refine ⟨⟨11,by decide⟩,?_⟩
                          simpa only [transform,Q11] using box181 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
  have ht₁ : x ≤ 2*y := by linarith
  have ht₂ : 2*z ≤ x := by linarith
  have ht₃ : 2*(y-z) ≤ x := by linarith
  by_cases hh : B ≤ (1/2:ℝ)
  · have hB : 0 ≤ B ∧ B ≤ (1/2:ℝ) := ⟨hB.1,hh⟩
    by_cases hh : C ≤ (1/2:ℝ)
    · have hC : 0 ≤ C ∧ C ≤ (1/2:ℝ) := ⟨hC.1,hh⟩
      by_cases hh : B ≤ (1/4:ℝ)
      · have hB : 0 ≤ B ∧ B ≤ (1/4:ℝ) := ⟨hB.1,hh⟩
        by_cases hh : C ≤ (1/4:ℝ)
        · have hC : 0 ≤ C ∧ C ≤ (1/4:ℝ) := ⟨hC.1,hh⟩
          by_cases hh : B ≤ (1/8:ℝ)
          · have hB : 0 ≤ B ∧ B ≤ (1/8:ℝ) := ⟨hB.1,hh⟩
            refine ⟨⟨80,by decide⟩,?_⟩
            simpa only [transform,Q80] using box2 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht₁ ht₂ ht₃
          · have hB : (1/8:ℝ) ≤ B ∧ B ≤ (1/4:ℝ) := ⟨by linarith,hB.2⟩
            refine ⟨⟨16,by decide⟩,?_⟩
            simpa only [transform,Q16] using box12 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht₁ ht₂ ht₃
        · have hC : (1/4:ℝ) ≤ C ∧ C ≤ (1/2:ℝ) := ⟨by linarith,hC.2⟩
          refine ⟨⟨80,by decide⟩,?_⟩
          simpa only [transform,Q80] using box16 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht₁ ht₂ ht₃
      · have hB : (1/4:ℝ) ≤ B ∧ B ≤ (1/2:ℝ) := ⟨by linarith,hB.2⟩
        by_cases hh : C ≤ (1/4:ℝ)
        · have hC : 0 ≤ C ∧ C ≤ (1/4:ℝ) := ⟨hC.1,hh⟩
          refine ⟨⟨16,by decide⟩,?_⟩
          simpa only [transform,Q16] using box19 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht₁ ht₂ ht₃
        · have hC : (1/4:ℝ) ≤ C ∧ C ≤ (1/2:ℝ) := ⟨by linarith,hC.2⟩
          by_cases hh : B ≤ (3/8:ℝ)
          · have hB : (1/4:ℝ) ≤ B ∧ B ≤ (3/8:ℝ) := ⟨hB.1,hh⟩
            refine ⟨⟨80,by decide⟩,?_⟩
            simpa only [transform,Q80] using box23 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht₁ ht₂ ht₃
          · have hB : (3/8:ℝ) ≤ B ∧ B ≤ (1/2:ℝ) := ⟨by linarith,hB.2⟩
            by_cases hh : C ≤ (3/8:ℝ)
            · have hC : (1/4:ℝ) ≤ C ∧ C ≤ (3/8:ℝ) := ⟨hC.1,hh⟩
              refine ⟨⟨16,by decide⟩,?_⟩
              simpa only [transform,Q16] using box28 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht₁ ht₂ ht₃
            · have hC : (3/8:ℝ) ≤ C ∧ C ≤ (1/2:ℝ) := ⟨by linarith,hC.2⟩
              refine ⟨⟨16,by decide⟩,?_⟩
              simpa only [transform,Q16] using box30 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht₁ ht₂ ht₃
    · have hC : (1/2:ℝ) ≤ C ∧ C ≤ 1 := ⟨by linarith,hC.2⟩
      by_cases hh : B ≤ (1/4:ℝ)
      · have hB : 0 ≤ B ∧ B ≤ (1/4:ℝ) := ⟨hB.1,hh⟩
        exfalso
        linarith [hC.1,hB.2,hCB]
      · have hB : (1/4:ℝ) ≤ B ∧ B ≤ (1/2:ℝ) := ⟨by linarith,hB.2⟩
        by_cases hh : C ≤ (3/4:ℝ)
        · have hC : (1/2:ℝ) ≤ C ∧ C ≤ (3/4:ℝ) := ⟨hC.1,hh⟩
          by_cases hh : B ≤ (3/8:ℝ)
          · have hB : (1/4:ℝ) ≤ B ∧ B ≤ (3/8:ℝ) := ⟨hB.1,hh⟩
            exfalso
            linarith [hC.1,hB.2,hCB]
          · have hB : (3/8:ℝ) ≤ B ∧ B ≤ (1/2:ℝ) := ⟨by linarith,hB.2⟩
            by_cases hh : C ≤ (5/8:ℝ)
            · have hC : (1/2:ℝ) ≤ C ∧ C ≤ (5/8:ℝ) := ⟨hC.1,hh⟩
              refine ⟨⟨11,by decide⟩,?_⟩
              simpa only [transform,Q11] using box32 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht₁ ht₂ ht₃
            · have hC : (5/8:ℝ) ≤ C ∧ C ≤ (3/4:ℝ) := ⟨by linarith,hC.2⟩
              exfalso
              linarith [hC.1,hB.2,hCB]
        · have hC : (3/4:ℝ) ≤ C ∧ C ≤ 1 := ⟨by linarith,hC.2⟩
          exfalso
          linarith [hC.1,hB.2,hCB]
  · have hB : (1/2:ℝ) ≤ B ∧ B ≤ 1 := ⟨by linarith,hB.2⟩
    by_cases hh : C ≤ (1/2:ℝ)
    · have hC : 0 ≤ C ∧ C ≤ (1/2:ℝ) := ⟨hC.1,hh⟩
      by_cases hh : B ≤ (3/4:ℝ)
      · have hB : (1/2:ℝ) ≤ B ∧ B ≤ (3/4:ℝ) := ⟨hB.1,hh⟩
        by_cases hh : C ≤ (1/4:ℝ)
        · have hC : 0 ≤ C ∧ C ≤ (1/4:ℝ) := ⟨hC.1,hh⟩
          refine ⟨⟨16,by decide⟩,?_⟩
          simpa only [transform,Q16] using box35 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht₁ ht₂ ht₃
        · have hC : (1/4:ℝ) ≤ C ∧ C ≤ (1/2:ℝ) := ⟨by linarith,hC.2⟩
          by_cases hh : B ≤ (5/8:ℝ)
          · have hB : (1/2:ℝ) ≤ B ∧ B ≤ (5/8:ℝ) := ⟨hB.1,hh⟩
            by_cases hh : C ≤ (3/8:ℝ)
            · have hC : (1/4:ℝ) ≤ C ∧ C ≤ (3/8:ℝ) := ⟨hC.1,hh⟩
              refine ⟨⟨16,by decide⟩,?_⟩
              simpa only [transform,Q16] using box40 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht₁ ht₂ ht₃
            · have hC : (3/8:ℝ) ≤ C ∧ C ≤ (1/2:ℝ) := ⟨by linarith,hC.2⟩
              refine ⟨⟨19,by decide⟩,?_⟩
              simpa only [transform,Q19] using box41 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht₁ ht₂ ht₃
          · have hB : (5/8:ℝ) ≤ B ∧ B ≤ (3/4:ℝ) := ⟨by linarith,hB.2⟩
            refine ⟨⟨19,by decide⟩,?_⟩
            simpa only [transform,Q19] using box45 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht₁ ht₂ ht₃
      · have hB : (3/4:ℝ) ≤ B ∧ B ≤ 1 := ⟨by linarith,hB.2⟩
        by_cases hh : C ≤ (1/4:ℝ)
        · have hC : 0 ≤ C ∧ C ≤ (1/4:ℝ) := ⟨hC.1,hh⟩
          by_cases hh : B ≤ (7/8:ℝ)
          · have hB : (3/4:ℝ) ≤ B ∧ B ≤ (7/8:ℝ) := ⟨hB.1,hh⟩
            refine ⟨⟨10,by decide⟩,?_⟩
            simpa only [transform,Q10] using box51 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht₁ ht₂ ht₃
          · have hB : (7/8:ℝ) ≤ B ∧ B ≤ 1 := ⟨by linarith,hB.2⟩
            refine ⟨⟨19,by decide⟩,?_⟩
            simpa only [transform,Q19] using box52 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht₁ ht₂ ht₃
        · have hC : (1/4:ℝ) ≤ C ∧ C ≤ (1/2:ℝ) := ⟨by linarith,hC.2⟩
          by_cases hh : B ≤ (7/8:ℝ)
          · have hB : (3/4:ℝ) ≤ B ∧ B ≤ (7/8:ℝ) := ⟨hB.1,hh⟩
            refine ⟨⟨19,by decide⟩,?_⟩
            simpa only [transform,Q19] using box57 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht₁ ht₂ ht₃
          · have hB : (7/8:ℝ) ≤ B ∧ B ≤ 1 := ⟨by linarith,hB.2⟩
            refine ⟨⟨19,by decide⟩,?_⟩
            simpa only [transform,Q19] using box61 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht₁ ht₂ ht₃
    · have hC : (1/2:ℝ) ≤ C ∧ C ≤ 1 := ⟨by linarith,hC.2⟩
      by_cases hh : B ≤ (3/4:ℝ)
      · have hB : (1/2:ℝ) ≤ B ∧ B ≤ (3/4:ℝ) := ⟨hB.1,hh⟩
        by_cases hh : C ≤ (3/4:ℝ)
        · have hC : (1/2:ℝ) ≤ C ∧ C ≤ (3/4:ℝ) := ⟨hC.1,hh⟩
          by_cases hh : B ≤ (5/8:ℝ)
          · have hB : (1/2:ℝ) ≤ B ∧ B ≤ (5/8:ℝ) := ⟨hB.1,hh⟩
            by_cases hh : C ≤ (5/8:ℝ)
            · have hC : (1/2:ℝ) ≤ C ∧ C ≤ (5/8:ℝ) := ⟨hC.1,hh⟩
              by_cases hh : B ≤ (9/16:ℝ)
              · have hB : (1/2:ℝ) ≤ B ∧ B ≤ (9/16:ℝ) := ⟨hB.1,hh⟩
                refine ⟨⟨11,by decide⟩,?_⟩
                simpa only [transform,Q11] using box64 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht₁ ht₂ ht₃
              · have hB : (9/16:ℝ) ≤ B ∧ B ≤ (5/8:ℝ) := ⟨by linarith,hB.2⟩
                by_cases hh : C ≤ (9/16:ℝ)
                · have hC : (1/2:ℝ) ≤ C ∧ C ≤ (9/16:ℝ) := ⟨hC.1,hh⟩
                  refine ⟨⟨19,by decide⟩,?_⟩
                  simpa only [transform,Q19] using box65 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht₁ ht₂ ht₃
                · have hC : (9/16:ℝ) ≤ C ∧ C ≤ (5/8:ℝ) := ⟨by linarith,hC.2⟩
                  refine ⟨⟨11,by decide⟩,?_⟩
                  simpa only [transform,Q11] using box66 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht₁ ht₂ ht₃
            · have hC : (5/8:ℝ) ≤ C ∧ C ≤ (3/4:ℝ) := ⟨by linarith,hC.2⟩
              by_cases hh : B ≤ (9/16:ℝ)
              · have hB : (1/2:ℝ) ≤ B ∧ B ≤ (9/16:ℝ) := ⟨hB.1,hh⟩
                exfalso
                linarith [hC.1,hB.2,hCB]
              · have hB : (9/16:ℝ) ≤ B ∧ B ≤ (5/8:ℝ) := ⟨by linarith,hB.2⟩
                refine ⟨⟨11,by decide⟩,?_⟩
                simpa only [transform,Q11] using box69 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht₁ ht₂ ht₃
          · have hB : (5/8:ℝ) ≤ B ∧ B ≤ (3/4:ℝ) := ⟨by linarith,hB.2⟩
            by_cases hh : C ≤ (5/8:ℝ)
            · have hC : (1/2:ℝ) ≤ C ∧ C ≤ (5/8:ℝ) := ⟨hC.1,hh⟩
              by_cases hh : B ≤ (11/16:ℝ)
              · have hB : (5/8:ℝ) ≤ B ∧ B ≤ (11/16:ℝ) := ⟨hB.1,hh⟩
                refine ⟨⟨19,by decide⟩,?_⟩
                simpa only [transform,Q19] using box72 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht₁ ht₂ ht₃
              · have hB : (11/16:ℝ) ≤ B ∧ B ≤ (3/4:ℝ) := ⟨by linarith,hB.2⟩
                refine ⟨⟨19,by decide⟩,?_⟩
                simpa only [transform,Q19] using box73 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht₁ ht₂ ht₃
            · have hC : (5/8:ℝ) ≤ C ∧ C ≤ (3/4:ℝ) := ⟨by linarith,hC.2⟩
              by_cases hh : B ≤ (11/16:ℝ)
              · have hB : (5/8:ℝ) ≤ B ∧ B ≤ (11/16:ℝ) := ⟨hB.1,hh⟩
                by_cases hh : C ≤ (11/16:ℝ)
                · have hC : (5/8:ℝ) ≤ C ∧ C ≤ (11/16:ℝ) := ⟨hC.1,hh⟩
                  refine ⟨⟨11,by decide⟩,?_⟩
                  simpa only [transform,Q11] using box76 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht₁ ht₂ ht₃
                · have hC : (11/16:ℝ) ≤ C ∧ C ≤ (3/4:ℝ) := ⟨by linarith,hC.2⟩
                  refine ⟨⟨11,by decide⟩,?_⟩
                  simpa only [transform,Q11] using box77 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht₁ ht₂ ht₃
              · have hB : (11/16:ℝ) ≤ B ∧ B ≤ (3/4:ℝ) := ⟨by linarith,hB.2⟩
                by_cases hh : C ≤ (11/16:ℝ)
                · have hC : (5/8:ℝ) ≤ C ∧ C ≤ (11/16:ℝ) := ⟨hC.1,hh⟩
                  refine ⟨⟨19,by decide⟩,?_⟩
                  simpa only [transform,Q19] using box80 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht₁ ht₂ ht₃
                · have hC : (11/16:ℝ) ≤ C ∧ C ≤ (3/4:ℝ) := ⟨by linarith,hC.2⟩
                  by_cases hh : a ≤ (231/250:ℝ)
                  · have ha : (23/25:ℝ) ≤ a ∧ a ≤ (231/250:ℝ) := ⟨ha.1,hh⟩
                    refine ⟨⟨11,by decide⟩,?_⟩
                    simpa only [transform,Q11] using box82 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht₁ ht₂ ht₃
                  · have ha : (231/250:ℝ) ≤ a ∧ a ≤ (116/125:ℝ) := ⟨by linarith,ha.2⟩
                    refine ⟨⟨11,by decide⟩,?_⟩
                    simpa only [transform,Q11] using box83 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht₁ ht₂ ht₃
        · have hC : (3/4:ℝ) ≤ C ∧ C ≤ 1 := ⟨by linarith,hC.2⟩
          by_cases hh : B ≤ (5/8:ℝ)
          · have hB : (1/2:ℝ) ≤ B ∧ B ≤ (5/8:ℝ) := ⟨hB.1,hh⟩
            exfalso
            linarith [hC.1,hB.2,hCB]
          · have hB : (5/8:ℝ) ≤ B ∧ B ≤ (3/4:ℝ) := ⟨by linarith,hB.2⟩
            by_cases hh : C ≤ (7/8:ℝ)
            · have hC : (3/4:ℝ) ≤ C ∧ C ≤ (7/8:ℝ) := ⟨hC.1,hh⟩
              by_cases hh : B ≤ (11/16:ℝ)
              · have hB : (5/8:ℝ) ≤ B ∧ B ≤ (11/16:ℝ) := ⟨hB.1,hh⟩
                exfalso
                linarith [hC.1,hB.2,hCB]
              · have hB : (11/16:ℝ) ≤ B ∧ B ≤ (3/4:ℝ) := ⟨by linarith,hB.2⟩
                by_cases hh : C ≤ (13/16:ℝ)
                · have hC : (3/4:ℝ) ≤ C ∧ C ≤ (13/16:ℝ) := ⟨hC.1,hh⟩
                  refine ⟨⟨11,by decide⟩,?_⟩
                  simpa only [transform,Q11] using box86 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht₁ ht₂ ht₃
                · have hC : (13/16:ℝ) ≤ C ∧ C ≤ (7/8:ℝ) := ⟨by linarith,hC.2⟩
                  exfalso
                  linarith [hC.1,hB.2,hCB]
            · have hC : (7/8:ℝ) ≤ C ∧ C ≤ 1 := ⟨by linarith,hC.2⟩
              exfalso
              linarith [hC.1,hB.2,hCB]
      · have hB : (3/4:ℝ) ≤ B ∧ B ≤ 1 := ⟨by linarith,hB.2⟩
        by_cases hh : C ≤ (3/4:ℝ)
        · have hC : (1/2:ℝ) ≤ C ∧ C ≤ (3/4:ℝ) := ⟨hC.1,hh⟩
          by_cases hh : B ≤ (7/8:ℝ)
          · have hB : (3/4:ℝ) ≤ B ∧ B ≤ (7/8:ℝ) := ⟨hB.1,hh⟩
            by_cases hh : C ≤ (5/8:ℝ)
            · have hC : (1/2:ℝ) ≤ C ∧ C ≤ (5/8:ℝ) := ⟨hC.1,hh⟩
              refine ⟨⟨19,by decide⟩,?_⟩
              simpa only [transform,Q19] using box89 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht₁ ht₂ ht₃
            · have hC : (5/8:ℝ) ≤ C ∧ C ≤ (3/4:ℝ) := ⟨by linarith,hC.2⟩
              by_cases hh : B ≤ (13/16:ℝ)
              · have hB : (3/4:ℝ) ≤ B ∧ B ≤ (13/16:ℝ) := ⟨hB.1,hh⟩
                by_cases hh : C ≤ (11/16:ℝ)
                · have hC : (5/8:ℝ) ≤ C ∧ C ≤ (11/16:ℝ) := ⟨hC.1,hh⟩
                  refine ⟨⟨19,by decide⟩,?_⟩
                  simpa only [transform,Q19] using box92 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht₁ ht₂ ht₃
                · have hC : (11/16:ℝ) ≤ C ∧ C ≤ (3/4:ℝ) := ⟨by linarith,hC.2⟩
                  refine ⟨⟨19,by decide⟩,?_⟩
                  simpa only [transform,Q19] using box94 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht₁ ht₂ ht₃
              · have hB : (13/16:ℝ) ≤ B ∧ B ≤ (7/8:ℝ) := ⟨by linarith,hB.2⟩
                refine ⟨⟨19,by decide⟩,?_⟩
                simpa only [transform,Q19] using box97 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht₁ ht₂ ht₃
          · have hB : (7/8:ℝ) ≤ B ∧ B ≤ 1 := ⟨by linarith,hB.2⟩
            by_cases hh : C ≤ (5/8:ℝ)
            · have hC : (1/2:ℝ) ≤ C ∧ C ≤ (5/8:ℝ) := ⟨hC.1,hh⟩
              refine ⟨⟨19,by decide⟩,?_⟩
              simpa only [transform,Q19] using box100 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht₁ ht₂ ht₃
            · have hC : (5/8:ℝ) ≤ C ∧ C ≤ (3/4:ℝ) := ⟨by linarith,hC.2⟩
              refine ⟨⟨51,by decide⟩,?_⟩
              simpa only [transform,Q51] using box102 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht₁ ht₂ ht₃
        · have hC : (3/4:ℝ) ≤ C ∧ C ≤ 1 := ⟨by linarith,hC.2⟩
          by_cases hh : B ≤ (7/8:ℝ)
          · have hB : (3/4:ℝ) ≤ B ∧ B ≤ (7/8:ℝ) := ⟨hB.1,hh⟩
            by_cases hh : C ≤ (7/8:ℝ)
            · have hC : (3/4:ℝ) ≤ C ∧ C ≤ (7/8:ℝ) := ⟨hC.1,hh⟩
              by_cases hh : B ≤ (13/16:ℝ)
              · have hB : (3/4:ℝ) ≤ B ∧ B ≤ (13/16:ℝ) := ⟨hB.1,hh⟩
                by_cases hh : C ≤ (13/16:ℝ)
                · have hC : (3/4:ℝ) ≤ C ∧ C ≤ (13/16:ℝ) := ⟨hC.1,hh⟩
                  by_cases hh : a ≤ (231/250:ℝ)
                  · have ha : (23/25:ℝ) ≤ a ∧ a ≤ (231/250:ℝ) := ⟨ha.1,hh⟩
                    refine ⟨⟨11,by decide⟩,?_⟩
                    simpa only [transform,Q11] using box107 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht₁ ht₂ ht₃
                  · have ha : (231/250:ℝ) ≤ a ∧ a ≤ (116/125:ℝ) := ⟨by linarith,ha.2⟩
                    by_cases hh : B ≤ (25/32:ℝ)
                    · have hB : (3/4:ℝ) ≤ B ∧ B ≤ (25/32:ℝ) := ⟨hB.1,hh⟩
                      refine ⟨⟨11,by decide⟩,?_⟩
                      simpa only [transform,Q11] using box109 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht₁ ht₂ ht₃
                    · have hB : (25/32:ℝ) ≤ B ∧ B ≤ (13/16:ℝ) := ⟨by linarith,hB.2⟩
                      refine ⟨⟨11,by decide⟩,?_⟩
                      simpa only [transform,Q11] using box110 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht₁ ht₂ ht₃
                · have hC : (13/16:ℝ) ≤ C ∧ C ≤ (7/8:ℝ) := ⟨by linarith,hC.2⟩
                  refine ⟨⟨11,by decide⟩,?_⟩
                  simpa only [transform,Q11] using box113 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht₁ ht₂ ht₃
              · have hB : (13/16:ℝ) ≤ B ∧ B ≤ (7/8:ℝ) := ⟨by linarith,hB.2⟩
                by_cases hh : C ≤ (13/16:ℝ)
                · have hC : (3/4:ℝ) ≤ C ∧ C ≤ (13/16:ℝ) := ⟨hC.1,hh⟩
                  refine ⟨⟨51,by decide⟩,?_⟩
                  simpa only [transform,Q51] using box116 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht₁ ht₂ ht₃
                · have hC : (13/16:ℝ) ≤ C ∧ C ≤ (7/8:ℝ) := ⟨by linarith,hC.2⟩
                  by_cases hh : a ≤ (231/250:ℝ)
                  · have ha : (23/25:ℝ) ≤ a ∧ a ≤ (231/250:ℝ) := ⟨ha.1,hh⟩
                    refine ⟨⟨11,by decide⟩,?_⟩
                    simpa only [transform,Q11] using box119 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht₁ ht₂ ht₃
                  · have ha : (231/250:ℝ) ≤ a ∧ a ≤ (116/125:ℝ) := ⟨by linarith,ha.2⟩
                    by_cases hh : B ≤ (27/32:ℝ)
                    · have hB : (13/16:ℝ) ≤ B ∧ B ≤ (27/32:ℝ) := ⟨hB.1,hh⟩
                      refine ⟨⟨11,by decide⟩,?_⟩
                      simpa only [transform,Q11] using box122 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht₁ ht₂ ht₃
                    · have hB : (27/32:ℝ) ≤ B ∧ B ≤ (7/8:ℝ) := ⟨by linarith,hB.2⟩
                      refine ⟨⟨11,by decide⟩,?_⟩
                      simpa only [transform,Q11] using box123 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht₁ ht₂ ht₃
            · have hC : (7/8:ℝ) ≤ C ∧ C ≤ 1 := ⟨by linarith,hC.2⟩
              by_cases hh : B ≤ (13/16:ℝ)
              · have hB : (3/4:ℝ) ≤ B ∧ B ≤ (13/16:ℝ) := ⟨hB.1,hh⟩
                exfalso
                linarith [hC.1,hB.2,hCB]
              · have hB : (13/16:ℝ) ≤ B ∧ B ≤ (7/8:ℝ) := ⟨by linarith,hB.2⟩
                by_cases hh : C ≤ (15/16:ℝ)
                · have hC : (7/8:ℝ) ≤ C ∧ C ≤ (15/16:ℝ) := ⟨hC.1,hh⟩
                  by_cases hh : a ≤ (231/250:ℝ)
                  · have ha : (23/25:ℝ) ≤ a ∧ a ≤ (231/250:ℝ) := ⟨ha.1,hh⟩
                    refine ⟨⟨11,by decide⟩,?_⟩
                    simpa only [transform,Q11] using box126 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht₁ ht₂ ht₃
                  · have ha : (231/250:ℝ) ≤ a ∧ a ≤ (116/125:ℝ) := ⟨by linarith,ha.2⟩
                    refine ⟨⟨11,by decide⟩,?_⟩
                    simpa only [transform,Q11] using box128 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht₁ ht₂ ht₃
                · have hC : (15/16:ℝ) ≤ C ∧ C ≤ 1 := ⟨by linarith,hC.2⟩
                  exfalso
                  linarith [hC.1,hB.2,hCB]
          · have hB : (7/8:ℝ) ≤ B ∧ B ≤ 1 := ⟨by linarith,hB.2⟩
            by_cases hh : C ≤ (7/8:ℝ)
            · have hC : (3/4:ℝ) ≤ C ∧ C ≤ (7/8:ℝ) := ⟨hC.1,hh⟩
              by_cases hh : B ≤ (15/16:ℝ)
              · have hB : (7/8:ℝ) ≤ B ∧ B ≤ (15/16:ℝ) := ⟨hB.1,hh⟩
                by_cases hh : C ≤ (13/16:ℝ)
                · have hC : (3/4:ℝ) ≤ C ∧ C ≤ (13/16:ℝ) := ⟨hC.1,hh⟩
                  refine ⟨⟨19,by decide⟩,?_⟩
                  simpa only [transform,Q19] using box131 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht₁ ht₂ ht₃
                · have hC : (13/16:ℝ) ≤ C ∧ C ≤ (7/8:ℝ) := ⟨by linarith,hC.2⟩
                  by_cases hh : a ≤ (231/250:ℝ)
                  · have ha : (23/25:ℝ) ≤ a ∧ a ≤ (231/250:ℝ) := ⟨ha.1,hh⟩
                    refine ⟨⟨19,by decide⟩,?_⟩
                    simpa only [transform,Q19] using box134 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht₁ ht₂ ht₃
                  · have ha : (231/250:ℝ) ≤ a ∧ a ≤ (116/125:ℝ) := ⟨by linarith,ha.2⟩
                    refine ⟨⟨19,by decide⟩,?_⟩
                    simpa only [transform,Q19] using box136 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht₁ ht₂ ht₃
              · have hB : (15/16:ℝ) ≤ B ∧ B ≤ 1 := ⟨by linarith,hB.2⟩
                by_cases hh : C ≤ (13/16:ℝ)
                · have hC : (3/4:ℝ) ≤ C ∧ C ≤ (13/16:ℝ) := ⟨hC.1,hh⟩
                  refine ⟨⟨19,by decide⟩,?_⟩
                  simpa only [transform,Q19] using box139 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht₁ ht₂ ht₃
                · have hC : (13/16:ℝ) ≤ C ∧ C ≤ (7/8:ℝ) := ⟨by linarith,hC.2⟩
                  refine ⟨⟨19,by decide⟩,?_⟩
                  simpa only [transform,Q19] using box141 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht₁ ht₂ ht₃
            · have hC : (7/8:ℝ) ≤ C ∧ C ≤ 1 := ⟨by linarith,hC.2⟩
              by_cases hh : B ≤ (15/16:ℝ)
              · have hB : (7/8:ℝ) ≤ B ∧ B ≤ (15/16:ℝ) := ⟨hB.1,hh⟩
                by_cases hh : C ≤ (15/16:ℝ)
                · have hC : (7/8:ℝ) ≤ C ∧ C ≤ (15/16:ℝ) := ⟨hC.1,hh⟩
                  by_cases hh : a ≤ (231/250:ℝ)
                  · have ha : (23/25:ℝ) ≤ a ∧ a ≤ (231/250:ℝ) := ⟨ha.1,hh⟩
                    by_cases hh : B ≤ (29/32:ℝ)
                    · have hB : (7/8:ℝ) ≤ B ∧ B ≤ (29/32:ℝ) := ⟨hB.1,hh⟩
                      refine ⟨⟨11,by decide⟩,?_⟩
                      simpa only [transform,Q11] using box146 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht₁ ht₂ ht₃
                    · have hB : (29/32:ℝ) ≤ B ∧ B ≤ (15/16:ℝ) := ⟨by linarith,hB.2⟩
                      refine ⟨⟨11,by decide⟩,?_⟩
                      simpa only [transform,Q11] using box147 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht₁ ht₂ ht₃
                  · have ha : (231/250:ℝ) ≤ a ∧ a ≤ (116/125:ℝ) := ⟨by linarith,ha.2⟩
                    by_cases hh : B ≤ (29/32:ℝ)
                    · have hB : (7/8:ℝ) ≤ B ∧ B ≤ (29/32:ℝ) := ⟨hB.1,hh⟩
                      refine ⟨⟨11,by decide⟩,?_⟩
                      simpa only [transform,Q11] using box150 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht₁ ht₂ ht₃
                    · have hB : (29/32:ℝ) ≤ B ∧ B ≤ (15/16:ℝ) := ⟨by linarith,hB.2⟩
                      refine ⟨⟨51,by decide⟩,?_⟩
                      simpa only [transform,Q51] using box152 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht₁ ht₂ ht₃
                · have hC : (15/16:ℝ) ≤ C ∧ C ≤ 1 := ⟨by linarith,hC.2⟩
                  by_cases hh : a ≤ (231/250:ℝ)
                  · have ha : (23/25:ℝ) ≤ a ∧ a ≤ (231/250:ℝ) := ⟨ha.1,hh⟩
                    refine ⟨⟨11,by decide⟩,?_⟩
                    simpa only [transform,Q11] using box155 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht₁ ht₂ ht₃
                  · have ha : (231/250:ℝ) ≤ a ∧ a ≤ (116/125:ℝ) := ⟨by linarith,ha.2⟩
                    by_cases hh : B ≤ (29/32:ℝ)
                    · have hB : (7/8:ℝ) ≤ B ∧ B ≤ (29/32:ℝ) := ⟨hB.1,hh⟩
                      exfalso
                      linarith [hC.1,hB.2,hCB]
                    · have hB : (29/32:ℝ) ≤ B ∧ B ≤ (15/16:ℝ) := ⟨by linarith,hB.2⟩
                      refine ⟨⟨11,by decide⟩,?_⟩
                      simpa only [transform,Q11] using box158 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht₁ ht₂ ht₃
              · have hB : (15/16:ℝ) ≤ B ∧ B ≤ 1 := ⟨by linarith,hB.2⟩
                by_cases hh : C ≤ (15/16:ℝ)
                · have hC : (7/8:ℝ) ≤ C ∧ C ≤ (15/16:ℝ) := ⟨hC.1,hh⟩
                  by_cases hh : a ≤ (231/250:ℝ)
                  · have ha : (23/25:ℝ) ≤ a ∧ a ≤ (231/250:ℝ) := ⟨ha.1,hh⟩
                    refine ⟨⟨19,by decide⟩,?_⟩
                    simpa only [transform,Q19] using box161 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht₁ ht₂ ht₃
                  · have ha : (231/250:ℝ) ≤ a ∧ a ≤ (116/125:ℝ) := ⟨by linarith,ha.2⟩
                    by_cases hh : B ≤ (31/32:ℝ)
                    · have hB : (15/16:ℝ) ≤ B ∧ B ≤ (31/32:ℝ) := ⟨hB.1,hh⟩
                      refine ⟨⟨19,by decide⟩,?_⟩
                      simpa only [transform,Q19] using box164 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht₁ ht₂ ht₃
                    · have hB : (31/32:ℝ) ≤ B ∧ B ≤ 1 := ⟨by linarith,hB.2⟩
                      refine ⟨⟨19,by decide⟩,?_⟩
                      simpa only [transform,Q19] using box166 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht₁ ht₂ ht₃
                · have hC : (15/16:ℝ) ≤ C ∧ C ≤ 1 := ⟨by linarith,hC.2⟩
                  by_cases hh : a ≤ (231/250:ℝ)
                  · have ha : (23/25:ℝ) ≤ a ∧ a ≤ (231/250:ℝ) := ⟨ha.1,hh⟩
                    by_cases hh : B ≤ (31/32:ℝ)
                    · have hB : (15/16:ℝ) ≤ B ∧ B ≤ (31/32:ℝ) := ⟨hB.1,hh⟩
                      refine ⟨⟨11,by decide⟩,?_⟩
                      simpa only [transform,Q11] using box169 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht₁ ht₂ ht₃
                    · have hB : (31/32:ℝ) ≤ B ∧ B ≤ 1 := ⟨by linarith,hB.2⟩
                      refine ⟨⟨19,by decide⟩,?_⟩
                      simpa only [transform,Q19] using box172 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht₁ ht₂ ht₃
                  · have ha : (231/250:ℝ) ≤ a ∧ a ≤ (116/125:ℝ) := ⟨by linarith,ha.2⟩
                    by_cases hh : B ≤ (31/32:ℝ)
                    · have hB : (15/16:ℝ) ≤ B ∧ B ≤ (31/32:ℝ) := ⟨hB.1,hh⟩
                      by_cases hh : C ≤ (31/32:ℝ)
                      · have hC : (15/16:ℝ) ≤ C ∧ C ≤ (31/32:ℝ) := ⟨hC.1,hh⟩
                        refine ⟨⟨11,by decide⟩,?_⟩
                        simpa only [transform,Q11] using box175 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht₁ ht₂ ht₃
                      · have hC : (31/32:ℝ) ≤ C ∧ C ≤ 1 := ⟨by linarith,hC.2⟩
                        refine ⟨⟨11,by decide⟩,?_⟩
                        simpa only [transform,Q11] using box177 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht₁ ht₂ ht₃
                    · have hB : (31/32:ℝ) ≤ B ∧ B ≤ 1 := ⟨by linarith,hB.2⟩
                      by_cases hh : C ≤ (31/32:ℝ)
                      · have hC : (15/16:ℝ) ≤ C ∧ C ≤ (31/32:ℝ) := ⟨hC.1,hh⟩
                        refine ⟨⟨19,by decide⟩,?_⟩
                        simpa only [transform,Q19] using box180 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht₁ ht₂ ht₃
                      · have hC : (31/32:ℝ) ≤ C ∧ C ≤ 1 := ⟨by linarith,hC.2⟩
                        refine ⟨⟨11,by decide⟩,?_⟩
                        simpa only [transform,Q11] using box182 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht₁ ht₂ ht₃

end QuaternionBalance
#print axioms QuaternionBalance.normalized_balancing
