
theorem through_million {n : ℕ} (hl : 53 ≤ n) (hu : n ≤ 1000001) : 1 < a n := by
  have h50001 : Verified 50001 4459 :=
    ⟨by decide,midpoint,fun _ h l => through_100000 h (by omega)⟩
  have h95001 : Verified 95001 8013 := extend h50001 (by decide) cert50001
  have h140001 : Verified 140001 11423 := extend h95001 (by decide) cert95001
  have h185001 : Verified 185001 14777 := extend h140001 (by decide) cert140001
  have h230001 : Verified 230001 18021 := extend h185001 (by decide) cert185001
  have h275001 : Verified 275001 21284 := extend h230001 (by decide) cert230001
  have h320001 : Verified 320001 24466 := extend h275001 (by decide) cert275001
  have h365001 : Verified 365001 27648 := extend h320001 (by decide) cert320001
  have h410001 : Verified 410001 30802 := extend h365001 (by decide) cert365001
  have h455001 : Verified 455001 33943 := extend h410001 (by decide) cert410001
  have h500001 : Verified 500001 36960 := extend h455001 (by decide) cert455001
  have h545001 : Verified 545001 40027 := extend h500001 (by decide) cert500001
  have h590001 : Verified 590001 43139 := extend h545001 (by decide) cert545001
  have h635001 : Verified 635001 46183 := extend h590001 (by decide) cert590001
  have h680001 : Verified 680001 49195 := extend h635001 (by decide) cert635001
  have h725001 : Verified 725001 52212 := extend h680001 (by decide) cert680001
  have h770001 : Verified 770001 55232 := extend h725001 (by decide) cert725001
  have h815001 : Verified 815001 58198 := extend h770001 (by decide) cert770001
  have h860001 : Verified 860001 61180 := extend h815001 (by decide) cert815001
  have h905001 : Verified 905001 64142 := extend h860001 (by decide) cert860001
  have h950001 : Verified 950001 67122 := extend h905001 (by decide) cert905001
  have h995001 : Verified 995001 70081 := extend h950001 (by decide) cert950001
  exact h995001.2.2 n hl hu
