import Prefix
namespace OpenMath.A299896.CoreScan

open BarData

def coeffPoint (c : Fin 128) (i j k : ℕ) : Vec :=
  shiftVector (ray (activeRay c 0)) i + shiftVector (ray (activeRay c 1)) j +
    shiftVector (ray (activeRay c 2)) k

def divide4 (p : Vec) : Vec := (p.1/4,p.2.1/4,p.2.2/4)

def divisible4 (p : Vec) : Bool :=
  p.1%4 == 0 && p.2.1%4 == 0 && p.2.2%4 == 0

def widthAt (bound : ℕ) (c : Fin 128) (j : Fin 3) (r : ℕ) : ℕ :=
  bound + 1 + variation (activeRay c j) - (if r=0 then 0 else 1)

def point (c : Fin 128) (r₀ r₁ r₂ m₀ m₁ m₂ : ℕ) : Vec :=
  divide4 (coeffPoint c r₀ r₁ r₂) + coeffPoint c m₀ m₁ m₂

def checkRowAt (bound : ℕ) (ok : Vec → Bool) (c : Fin 128) (r₀ r₁ r₂ m₀ : ℕ) : Bool :=
  (List.range (widthAt bound c 1 r₁)).all fun m₁ =>
  (List.range (widthAt bound c 2 r₂)).all fun m₂ =>
    let p := point c r₀ r₁ r₂ m₀ m₁ m₂
    FastChart.locate p != c || ok p

def checkConeAt (bound : ℕ) (ok : Vec → Bool) (c : Fin 128) : Bool :=
  (List.range 4).all fun r₀ => (List.range 4).all fun r₁ => (List.range 4).all fun r₂ =>
    !divisible4 (coeffPoint c r₀ r₁ r₂) ||
      (List.range (widthAt bound c 0 r₀)).all fun m₀ => checkRowAt bound ok c r₀ r₁ r₂ m₀

theorem checkConeAt_point {bound : ℕ} {ok : Vec → Bool} {c : Fin 128} (h : checkConeAt bound ok c = true)
    {r₀ r₁ r₂ m₀ m₁ m₂ : ℕ} (h₀ : r₀ < 4) (h₁ : r₁ < 4) (h₂ : r₂ < 4)
    (hd : divisible4 (coeffPoint c r₀ r₁ r₂) = true)
    (hm₀ : m₀ < widthAt bound c 0 r₀) (hm₁ : m₁ < widthAt bound c 1 r₁) (hm₂ : m₂ < widthAt bound c 2 r₂)
    (hc : FastChart.locate (point c r₀ r₁ r₂ m₀ m₁ m₂) = c) :
    ok (point c r₀ r₁ r₂ m₀ m₁ m₂) = true := by
  simp only [checkConeAt, checkRowAt, List.all_eq_true, List.mem_range] at h
  specialize h r₀ h₀ r₁ h₁ r₂ h₂
  simp only [hd, Bool.not_true, Bool.false_or, List.all_eq_true, List.mem_range] at h
  simpa [hc] using h m₀ hm₀ m₁ hm₁ m₂ hm₂

/- The original independent Bellman certificate tested the larger bound
three plus the ray variation. -/
abbrev width := widthAt 3
abbrev checkRow := checkRowAt 3
abbrev checkCone := checkConeAt 3

theorem checkCone_point {ok : Vec → Bool} {c : Fin 128} (h : checkCone ok c = true)
    {r₀ r₁ r₂ m₀ m₁ m₂ : ℕ} (h₀ : r₀ < 4) (h₁ : r₁ < 4) (h₂ : r₂ < 4)
    (hd : divisible4 (coeffPoint c r₀ r₁ r₂) = true)
    (hm₀ : m₀ < width c 0 r₀) (hm₁ : m₁ < width c 1 r₁) (hm₂ : m₂ < width c 2 r₂)
    (hc : FastChart.locate (point c r₀ r₁ r₂ m₀ m₁ m₂) = c) :
    ok (point c r₀ r₁ r₂ m₀ m₁ m₂) = true :=
  checkConeAt_point h h₀ h₁ h₂ hd hm₀ hm₁ hm₂ hc

end OpenMath.A299896.CoreScan

/-! Exhaustion of the Bellman core by whole and fractional coordinates.
A chart coordinate is an integer number of quarters. Taking its quotient and
remainder by four separates translations along rays from the lattice residue.
The resulting residue vector is divisible by four as a consequence of the
integer reconstruction identity. -/

namespace OpenMath.A299896.CoreScan

open BarData

set_option maxRecDepth 10000 in
private theorem split_ray (v : Vec) {z : ℤ} (hz : 0 ≤ z) :
    z • v = shiftVector v (z.toNat % 4) + (4 : ℤ) • shiftVector v (z.toNat / 4) := by
  rw [shiftVector_eq_smul, shiftVector_eq_smul, ← natCast_zsmul v (z.toNat % 4),
    ← natCast_zsmul v (z.toNat / 4), ← mul_zsmul, ← add_zsmul]
  congr 1
  omega

set_option maxRecDepth 10000 in
private theorem split_width {z : ℤ} {d B : ℕ} (ub : z ≤ 4 * ((B : ℤ) + d)) :
    z.toNat / 4 < B + 1 + d - (if z.toNat % 4 = 0 then 0 else 1) := by
  split_ifs <;> omega

set_option maxRecDepth 10000 in
private theorem divide_remainder {p a b : Vec} (h : (4:ℤ) • p = a + (4:ℤ) • b) :
    divisible4 a = true ∧ divide4 a + b = p := by
  rcases p with ⟨px,py,pz⟩
  rcases a with ⟨ax,ay,az⟩
  rcases b with ⟨bx,by_,bz⟩
  have hx := congrArg Prod.fst h
  have hy := congrArg (fun v : Vec => v.2.1) h
  have hz := congrArg (fun v : Vec => v.2.2) h
  simp at hx hy hz
  simp [divisible4, divide4, Prod.ext_iff]
  omega

/- For a chart containing a core point, recover all six bounded loop
indices. The common denominator four in the three row coordinates is
accounted for by the single lattice divisibility test. -/
set_option maxRecDepth 10000 in
theorem core_indicesAt (B : ℕ) {p : Vec} {c : Fin 128} (hc : hasPoint c p = true)
    (bound : ∀ j, dot (row4 c j) p ≤ 4 * ((B : ℤ) + variation (activeRay c j))) :
    ∃ r₀ r₁ r₂ m₀ m₁ m₂,
      r₀ < 4 ∧ r₁ < 4 ∧ r₂ < 4 ∧ divisible4 (coeffPoint c r₀ r₁ r₂) = true ∧
      m₀ < widthAt B c 0 r₀ ∧ m₁ < widthAt B c 1 r₁ ∧ m₂ < widthAt B c 2 r₂ ∧
      point c r₀ r₁ r₂ m₀ m₁ m₂ = p := by
  let u (j : Fin 3) := dot (row4 c j) p
  let r (j : Fin 3) := (u j).toNat % 4
  let m (j : Fin 3) := (u j).toNat / 4
  have hn (j : Fin 3) : 0 ≤ u j := (hasPoint_iff c p).mp hc j
  have hm (j : Fin 3) : m j < widthAt B c j (r j) := split_width (bound j)
  have recon : (4 : ℤ) • p = coeffPoint c (r 0) (r 1) (r 2) +
      (4 : ℤ) • coeffPoint c (m 0) (m 1) (m 2) := by
    rw [reconstruct c p]
    change u 0 • _ + u 1 • _ + u 2 • _ = _
    rw [split_ray _ (hn 0), split_ray _ (hn 1), split_ray _ (hn 2)]
    simp only [coeffPoint, smul_add, r, m]
    abel
  obtain ⟨div, eq⟩ := divide_remainder recon
  exact ⟨r 0,r 1,r 2,m 0,m 1,m 2, Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide),
    Nat.mod_lt _ (by decide), div, hm 0, hm 1, hm 2, eq⟩

set_option maxRecDepth 10000 in
theorem core_indices {p : Vec} {c : Fin 128} (hc : hasPoint c p = true)
    (inside : (foldIn c p).2.2 = true) :
    ∃ r₀ r₁ r₂ m₀ m₁ m₂,
      r₀ < 4 ∧ r₁ < 4 ∧ r₂ < 4 ∧ divisible4 (coeffPoint c r₀ r₁ r₂) = true ∧
      m₀ < width c 0 r₀ ∧ m₁ < width c 1 r₁ ∧ m₂ < width c 2 r₂ ∧
      point c r₀ r₁ r₂ m₀ m₁ m₂ = p := by
  apply core_indicesAt 3 hc
  intro j
  simp only [foldIn, Bool.and_eq_true, decide_eq_true_eq] at inside
  fin_cases j
  · exact inside.1.1
  · exact inside.1.2
  · exact inside.2

/- A successful finite scan implies the check at every lattice point in
the executable core, including points on common faces. -/
set_option maxRecDepth 10000 in
theorem core_checked_of_cones {F : RationalFan (Fin 66) (Fin 128) Vec}
    (M : ChartModel F) (ok : Vec → Bool) (scan : ∀ c, checkCone ok c = true)
    (p : Vec) (inside : (fold p).2.2 = true) : ok p = true := by
  let c := FastChart.locate p
  have hc : hasPoint c p = true := FastChart.locates p
  rw [M.fold_eq_foldIn hc] at inside
  obtain ⟨r₀,r₁,r₂,m₀,m₁,m₂,hr₀,hr₁,hr₂,hd,hm₀,hm₁,hm₂,hp⟩ := core_indices hc inside
  have hloc : FastChart.locate (point c r₀ r₁ r₂ m₀ m₁ m₂) = c := by rw [hp]
  have h := checkCone_point (scan c) hr₀ hr₁ hr₂ hd hm₀ hm₁ hm₂ hloc
  simpa only [hp] using h

/- A bound B on the whole-coordinate part lets the same loop exhaust the
sharper core, with copies of the same boundary point assigned to one chart. -/
set_option maxRecDepth 10000 in
theorem core_checked_of_conesAt {F : RationalFan (Fin 66) (Fin 128) Vec}
    (M : ChartModel F) (B : ℕ) (ok : Vec → Bool) (scan : ∀ c, checkConeAt B ok c = true)
    (p : Vec) (inside : F.coreAt B (fun i => variation i) p) : ok p = true := by
  let c := FastChart.locate p
  have hc : hasPoint c p = true := FastChart.locates p
  have bound (j : Fin 3) : dot (row4 c j) p ≤ 4 * ((B : ℤ) + variation (activeRay c j)) := by
    have hj := inside (activeRay c j)
    rw [M.on_row c p hc j, div_le_iff₀ (by norm_num : (0 : ℚ) < 4), mul_comm] at hj
    change (dot (row4 c j) p : ℚ) ≤ 4 * ((B : ℚ) + (variation (activeRay c j) : ℚ)) at hj
    exact_mod_cast hj
  obtain ⟨r₀,r₁,r₂,m₀,m₁,m₂,hr₀,hr₁,hr₂,hd,hm₀,hm₁,hm₂,hp⟩ := core_indicesAt B hc bound
  have hloc : FastChart.locate (point c r₀ r₁ r₂ m₀ m₁ m₂) = c := by rw [hp]
  have h := checkConeAt_point (scan c) hr₀ hr₁ hr₂ hd hm₀ hm₁ hm₂ hloc
  simpa only [hp] using h

end OpenMath.A299896.CoreScan

/-! A finite cover proof for comparing the coordinates of two cones.
Each bit labels one of the 128 concrete cones. Each selected form belongs
to an actual chart, including at shared faces. -/
namespace OpenMath.A299896.BarData

abbrev Form := Fin 326

def formTable : Array (Fin 66 × Fin 128 × Nat) := #[
  (44,3,0xff07efc011a78401adf02063fb067c48), (44,4,0x9c8d03fe85857fe400fff9844c001f6),
  (44,0,0xf9fff038f8007f800f0026782001fc41), (44,60,0xf00890707ff041fd0003807dffc03c6),
  (55,0,0x3fe7f857fe500fff86cef803f7), (55,14,0xff0fe1c019e785198dc03e73fb467c40),
  (55,16,0xfffff03ff800278b8c003e79e145bc40), (55,3,0xe000fc707ff843ff00f1807dffc03ee),
  (55,53,0xff000fc007ff8419ccf01067dbf60040), (55,57,0x9dcf03ff8007ffe020cfe1844c00146),
  (41,0,0xff000fc007ff8419fdf00067dbbe6e09), (41,76,0x3fccf03ff87857fe400cfe39c6c00146),
  (41,75,0xfffff03ff8002f8b8c003e79e144bc40), (41,4,0xe000fc707ff843ff00f1807dffc03f6),
  (41,40,0xc00003f07f807fe400fff87ced003c6), (41,57,0xff2fe1c0180784018fc02071fb07fc40),
  (15,2,0xff000fc007ff8419fdf00067dbbe6e0c), (15,69,0xf1fff038f8007be00ff0e7f82003fc19),
  (15,26,0xfffff03ff800278b8c003e79e544bc40), (15,8,0xc0330fc00787b801bff301c6393fffb9),
  (15,1,0xff00e00019ef851f8c003e63fbc60c42), (15,51,0x40ff1fc03000f8003fffc1d82003fc39),
  (7,26,0xff1fc0f000f8e037ffc198242bffb9), (7,65,0xff0fe1c019e7851b8dc03e73fb463c40),
  (7,66,0xff000fc007ff841dfdf00067dbbe6e08), (7,97,0xfffff01b980027018d403e792106bc40),
  (7,1,0xfc0079798007ff30186183ffbbf), (7,98,0xf1fff03cf8007bc00ff0e7f82003fc19),
  (19,23,0xff0fe1c019ef85198dc03e73fbc63c40), (19,2,0xff1fc0f000f8e037ffc198202bffbd),
  (19,66,0xfffff03ff800278f8c003e79e144bc40), (19,62,0xc0330fc00797b801fff301c6393ffeb9),
  (19,1,0xfff03cf8007be00300e7f82401fc13), (32,7,0xff7038f8007be0033fc1f82001fdb9),
  (32,20,0xff00e1c017ff8419cc003867fbd60c40), (32,2,0x3fcef03ff80007fe00003e79e4c00446),
  (32,9,0xc0372fc01007a801bff00066312ffe39), (62,52,0xff0fe3c019e785198dd03e73fb463c40),
  (62,3,0xfff03ff8007be6020fff98244191ff), (62,61,0x3fe7f857fe700fff86cef803f6),
  (62,53,0x31fff03ff8007bc00320fe782001fc40), (62,106,0xe000d3f07fe043ec00c3e07dff803c6),
  (53,39,0x3fccf03ff87847fe400dfeb9c6c00146), (53,4,0xffffffc01807a801aff000793107fc19),
  (53,5,0xff000fc007ff8419fdf00067dbbe6e28), (53,40,0xfffff000f8007b018fc027782007fc00),
  (53,49,0xff0009c007ff841fc8021807dbfc03c6), (43,5,0xf1fff038f8007bc00ff0e7f82003fc39),
  (43,9,0xff00e03f0fff071fc8003e67dfd40246), (43,60,0xffffffc01807a801bff000793107fc09),
  (43,7,0x3fccf03ff87847fe400cfe39c6c001c6), (43,19,0xff00e9c011e784198dc02067fb2e2c40),
  (43,49,0x11fff03ff8007be2000fffb824409040), (3,41,0xf01e3fe6187ae6723fcb8c04b9c3bf),
  (3,6,0xff000fc007ff8419fdf00067dbbe6e48), (3,42,0xc0ff76c0f800fb002ff005f82003fc19),
  (3,44,0xfc007ff801ff0f31007dbfe03ae), (3,45,0xffffffc01807a801aff020793107fc09),
  (21,6,0xd0103fe0187be6720fff8804d803ff), (21,120,0xff230fc001878001bff00067392ffc39),
  (21,74,0xfc007ff843e700f0007dff803bf), (21,111,0xfff000f8007bc037f0c1f82003fc39),
  (10,6,0xf1fff038f8007bc00ff0e7f82003fc59), (10,67,0xfc007ffd87c73ffc1861ebb43bf),
  (10,74,0xffffffc01807ac01aff000793107fc09), (10,22,0xf01e3fe6187ae6723fc18c04f9c3bf),
  (10,30,0xc0000fc007a78001bff00047db3ffe39), (10,44,0xff103ff8007be0022fdf982401d1b9),
  (27,48,0xf1fff038f8007bc00ff5e7f82003fc19), (27,7,0xff000fc007ff8419fdf00067dbbe6e88),
  (27,8,0xff00e03f0fff071fc8003e67dfd40146), (27,49,0xf6230fc001878001bff20067392ffc39),
  (27,51,0xff4cf03fd86807ff80083e71c7c00042), (47,9,0xfff03ff8007be6020fff98244193f7),
  (47,34,0xff0fe1c019e785198dc03e77fb463c40), (47,21,0xffffffc01807a801aff000793127fc09),
  (47,20,0x3fccf03ff87847fe400cfe39c6d00146), (47,19,0xff7000f8007bc037f0c1f8200bfc39),
  (47,90,0xff00e03f1ff8071f88003e71dbc40040), (46,12,0xf11e3fe6187ae6723fc18c04b9d3bf),
  (46,10,0xff00e03f0fff071fc8003e67dfd40446), (46,13,0xfc007ffd87473ffc1861ebb63bf),
  (46,29,0x3fcef03ff87847fe400cfe39e6c00146), (46,11,0xe000fc007ff841ffc000007dbfe0b86),
  (50,10,0xfff03ff8007be6020fff98244195f7), (50,59,0xe000fc707ff843ff80f1807dffc03e6),
  (50,58,0xfc007ffd87477ffc1861ebb43bf), (50,38,0x3fccf03ff87847fe400cfe79c6c00146),
  (50,11,0xf11e24e00078e0733fc1880439fbbf), (50,126,0xff00803f07f8073fc0083e07dfd00146),
  (33,29,0xff103cf0007ae0723fc1982419d3bf), (33,37,0xff0009c007ff841fc8001867dbfc03c6),
  (33,10,0xfc0079798007ff30186183fffbd), (33,109,0x900f03fe87847fe400cfe10c6d003c6),
  (58,13,0xfff03ff8007be6020fff982441b1f7), (58,17,0xe000fc707ff843ff00f1807dffe03e6),
  (58,58,0xff00e03f0fff071fcc003e67dfd40046), (58,54,0xfc607fc507670ffc1860eb803bf),
  (58,11,0x3fcef03ff80007fe00003e79e4c00c42), (58,56,0xf01e3fe6187ae6733fc18c04b9c3bf),
  (54,12,0xff000fc007ff8419fdf00067dbbe7e08), (54,117,0xf8103fe8587bfe400fff9804d003f6),
  (54,112,0xff4ff03f9868071f88003e71fbc40440), (54,15,0xfc007ffd87473ffc1861ebbc3bf),
  (45,12,0x39fff03ff80067fe0000fe3864c09042), (45,14,0xfc007ff801ff1f30007dbfe43ae),
  (45,13,0xff00e00019ef851f8c003e63fbc62c40), (45,16,0x3fe6587afe720fc18c04f903bf),
  (63,52,0xe000fc707ff843ff09f1807dffc03e6), (63,14,0xfff03ff8007be6020fff982441d1f7),
  (63,54,0xff0ee01b1863871b8c403e71fb460c40), (63,53,0xd0103fe0187be6722fdf8804d803bf),
  (63,56,0xfffff03ff800278b8d003e79e144bc40), (42,15,0xff2fe1c019e785198dc03e73fb46bc40),
  (42,75,0x3fe7f85ffe500fff86cef803f6), (42,16,0xff000fc007ff8419fdf00067dbbf6e08),
  (42,77,0x3fdcf03ff87867fe400cfe39c6c00146), (42,57,0xfc007ff803e720f0007dff803bf),
  (49,17,0xb00fe46610f8e073ffc18c043bc3bf), (49,18,0xff4cf03fd86807ff88003e71c7c40042),
  (49,58,0xfff03cf8007be00700e7f82401fc11), (49,80,0x92707ff04fe500f1807dff803e6),
  (65,55,0xf01e7fe6187ae672bfc18c04b9c3bf), (65,17,0xfffff03ff800278b8c003e79e146bc40),
  (65,79,0xff00e03f0fff871fc8003e67dfd40046), (65,54,0x31fff03ff8007bc00340fe782001fc40),
  (65,103,0xe0009bf07fe043ec00c3e07dff803c6), (52,18,0xf1fff038f8007bc10ff0e7f82007fc19),
  (52,28,0x3fe7f857fe500fff86def803f6), (52,80,0xff1fc0f001f8e037ffc198202bffb9),
  (52,24,0x3fccf03ff87847fec00cfe39c7c00146), (52,81,0xf24661e78e4723fc18e04b943bf),
  (61,18,0xfc007ffd87473ffc1861ebf43bf), (61,127,0xbfccf03ff87847fe400cfe39c6c00146),
  (61,59,0xff1fc0f000f8e03fffc198202bffb9), (61,64,0xf00803f07f807ffc00c3e07dfd003c6),
  (61,126,0x40ff7038f8007be0033fc1f82001fc39), (56,21,0xff00e03f0fff071fc8003e67dff40046),
  (56,61,0xf1fff038f8007bc02ff0e7f82003fc19), (56,60,0xfff03ff8007be6120fff98244191f7),
  (56,106,0xfffff6c01801a1018df024792107fc00), (56,19,0x900d03fe87847fe400cfe10c6d803c6),
  (56,107,0xff0fe9c019e785198dc03e73fb463c40), (34,20,0xff1fc0f000f8e037ffc198203bffb9),
  (34,84,0xff4ef03f9878071f88003e71fbc40440), (34,89,0xff0fe1c01be785198dc03e73fb463c40),
  (34,62,0xfff03ff8007be6420fff98244191f7), (34,90,0xc0ff0fc01407b8013ff001ce202ffc39),
  (48,33,0xf00d03fcff807fe400c3e17ced00146), (48,104,0xc0ff7fc0f800fb002ff001f82003fc19),
  (48,21,0xf8103fe8007be6720fc198043983bf), (48,82,0xff4ff000980787098c003e71fb463c40),
  (20,22,0x31fff03ff8007bc20300fe782041fc40), (20,23,0xfc007ff8011fff300061bbffab9),
  (20,66,0xf11e24e00078e4733fc1880439f3bf), (20,67,0xff2fe1c0180784098dc02071fb07fc40),
  (2,43,0xf1fff039f8007bc00ff0eff82003fc19), (2,22,0xff000fc007ff8419fdf00067dbfe6e08),
  (2,65,0xfc007ffd87673ffc1861ebb43bf), (2,44,0xff07efc011a784018df03063fb067c40),
  (2,97,0xb00fe6661078e073ffc18c0439c3bf), (11,23,0xfff03ff8007be6020fff9824c191f7),
  (11,86,0xff272fc011e78001adf00067bb27fc08), (11,83,0xb10fc0261cf86073ffc18e003bf3bd),
  (11,68,0xfffff03ff800279b8c003e79e144bc40), (36,24,0xfffff000f8007b018fc026792107fc00),
  (36,25,0xe2767f878f6720fc18e0eb803bf), (36,28,0xb30fc02007f8003ff3018e302ffeb9),
  (36,31,0x9dcf03ff8007ffe000cfe18c4c00146), (40,24,0xfc007ffd87473ffc1861fbb43bf),
  (40,121,0xf3fff038f8007bc00ff0e7f82003fc19), (40,32,0x3fe7f857fe500fff87cef803f6),
  (40,63,0xc0ff3fc03001f801bff001f82007fc39), (40,122,0xdc8d03fe85857fe400fff9844c001c6),
  (39,25,0xfffff03ff800278b8c003e79e344bc40), (39,87,0xf01e3fe6987ae6723fc18c04b9c3bf),
  (39,27,0xffffffc01807a801aff000793907fc09), (39,85,0xd8103fe8787bfe400fff9804d003f6),
  (39,88,0xc0ff0fc01107b8013ff001ce202ffc39), (23,25,0xc0330fc007a7b801bff301c63b3ffeb9),
  (23,67,0xfff03ff8007bee020fff98244191f7), (23,31,0xffffffc01807a801aff00079b107fc09),
  (23,68,0xf01e3fe6587af6723fc18c04b9c3bf), (23,30,0xf9fff038f8007f800f0026786001fc40),
  (16,69,0x310fc00607f8603fffc186003ffbb9), (16,98,0xff0ee03f1863871b8c003e71fb460c40),
  (16,26,0xe000fc007ff841ffc000007dffe0386), (16,71,0xf1fff000f801fb810ff000782007fc09),
  (51,27,0x3fccf03ff87847fe400cfe39cec00146), (51,82,0xff1fc0f004f8e037ffc198202bffb9),
  (51,28,0xfffff03ff800278b8c003e79f144bc40), (51,33,0xf01e3fe6187ae6723fc18e04b9c3bf),
  (51,81,0xf1fff000f803fb010ff000782007fc09), (51,88,0x103fe7f853fe400fff8804d003f6),
  (31,29,0xff000fc007ff8419fdf00067fbbe6e08), (31,114,0xdc103fe8587bfe400fff9804d003f6),
  (31,113,0xb30fc02614f86073ffc18e003bf3bd), (31,92,0xff00e03f1fff071fc8003e67dfd40046),
  (24,31,0xfc007ffd87473ffc1869ebb43bf), (24,123,0xf9fff038f8007bc00ff0e7f82003fc19),
  (24,74,0xfff03ff8007fe6020fff98244191f7), (24,32,0xc0330fc00787b801bff301c7393ffeb9),
  (24,30,0x3fe6587afe720fc18c44f803bf), (24,122,0xf6ff3fc01001b801aff001782007fc19),
  (60,87,0x3fccf03ffaf847fe400cfe39c6c00146), (60,33,0xffffffc01807a801aff0007b3107fc09),
  (60,34,0xff1fc0f000f8e037ffc19c202bffb9), (60,88,0xfffff000190385018dc02671fb06bc40),
  (60,90,0xff103ce4007ae0723fc1980419d3bf), (14,35,0xc0b30fc00787b801bff301ce393ffeb9),
  (14,95,0xff00e03f8fff071fc8003e67dfd40046), (14,93,0xfc027ffd87473ffc1861ebb43bf),
  (14,108,0xff4ff1c019e785198dc03e73fb463c40), (14,94,0x92747fe04fe500f1807dff803e6),
  (29,35,0xfffff0001803a5018dc02679fb06bc40), (29,76,0xf0707fe507e700fc187dff803b6),
  (29,75,0xc0000fc007a78801bff000479b3ffe39), (29,93,0x3f00f03fe87807fec0003e31dfc00046),
  (26,35,0x3fe7f857fe500fff8ecef803f6), (26,116,0xff372fc011a78001adf00067bb27fc08),
  (26,119,0xffcef03f9868071f88003e71fbc40440), (26,77,0xfc007fff87473ffc1861ebb43bf),
  (5,36,0xff00e03f0fff071fc8003e77dfd40046), (5,118,0xf10fc02614f86073ffc18e003bf3bd),
  (5,115,0xff2f2fc011a78001adf00067bb27fc08), (5,108,0x103fe7f857fe500fff86cef803f6),
  (18,36,0xf81e3fe6187ae6723fc19c04b9c3bf), (18,109,0xff002fc007ff8419fdf00067dbbe6e08),
  (18,91,0x3feff857fe500fff86cef803f6), (18,92,0xc0370fc01787b801bff301c6393ffeb9),
  (18,110,0xf00c90707ff041fc0003807dffc03c6), (17,36,0xc0ff1fc01007b8013ff001de202ffc39),
  (17,72,0xe00093f07fe073ec00c3e07dff803c6), (17,95,0xf24e61c78e4723fc18e04b943bf),
  (17,91,0xff00e9c019e784198dc02067fb262c40), (38,125,0xae000fc707ff843ff00f1807dffc03e6),
  (38,37,0xfff03ff8007be6020fffb8244191f7), (38,38,0xff1fc0f000f8e037ffc1d8202bffb9),
  (38,124,0x19c8d03fe85857fe400fff9844c001c6), (38,126,0x40310fc00607f8003fffc186003ffbb9),
  (22,37,0xc0330fc00787b801bff301e6393ffeb9), (22,111,0x803fe7f857fe500fff86cef803f6),
  (22,109,0xff3fc0f000f8e037ffc198202bffb9), (22,120,0xf000fc707ff843ff00f1807dffc03e6),
  (22,110,0xf8503fe8007be6720fc198041983bf), (22,124,0xf6000fc007ff8011fdf200079bbe42a8),
  (25,39,0xe000fc707ff843ff00f5887dffc03e6), (25,76,0xffffffc01807b801aff000793107fc09),
  (25,47,0xff4cf03fd86807ff8000be71c7c00042), (25,40,0xf6230fc001878001bff00167392ffc39),
  (25,78,0xfffff03ff800678b8c003e79e144bc40), (28,39,0xf2ff3fc01001b801aff001f82007fc19),
  (28,50,0xbf00803f07f8073fc00c3e07dfd00146), (28,46,0xfffff03ff80067c20000fe7820409440),
  (28,48,0xe6000fc007ff8011fdf300079bbe42a8), (8,41,0xfffff2c01801a1018df026792107fc00),
  (8,96,0xfc707fc507670bfc1860eb803bf), (8,43,0xff000fc007ff8419ccd01867dbf60040),
  (8,100,0xff1678f0007ae033ffc1982001f1b9), (1,41,0xe000fd707ff843ff00f1a07dffc03e6),
  (1,72,0xffffffc01807a901aff000793107fc09), (1,73,0xff1fc0f000fae037ffc198202bffb9),
  (1,42,0xff07efc011a784018df02463fb067c40), (1,99,0xb00fec661078e073ffc18c0439c3bf),
  (9,45,0xe000fc707ff843ff00f3807dffc03e6), (9,91,0xff1fc0f800f8e037ffc198202bffb9),
  (9,111,0xff008fc007ff8419fdf00067dbbe6e08), (9,42,0xc3f07f850fe700fdf860ef803b6),
  (9,72,0xf01e3fe6187be6723fc18c04b9c3bf), (9,110,0xc0376fc01007a801bff00066312ffc39),
  (4,46,0xc0330fc00787b801bff741c6393ffeb9), (4,69,0xff00e03f0fff073fc8003e67dfd40046),
  (4,47,0xfffff000f8007b018fc0a6782007fc00), (4,51,0xff0009c007ff841fc8081807dbfc03c6),
  (4,70,0xfffff03ff80027cb8c003e79e144bc40), (13,70,0xe000fc707ff847ff00f1807dffc03e6),
  (13,93,0xffffffc03807a801aff000793107fc09), (13,71,0xff00e03f0fff079fc8003e67dfd40046),
  (13,47,0xfc007ff801071ffc1861bbe43bd), (13,78,0xc0330fc00787f801bff301c6393ffeb9),
  (13,94,0xff4ff000d80387098c003e71fb463c40), (57,52,0xff103ff8007be0023fcf982401d1b9),
  (57,102,0xff0081d307ff841fc8003e67dbd40040), (57,55,0xfffff019980027018dc03e792106bc40),
  (57,105,0xe3f07f850fe700fdb860ef803b6), (37,64,0x310fc00607f8013fffc186003ffbb9),
  (37,121,0xe00003f07f807fe400ffe87ced003c6), (37,125,0x31fff03ff8007be2000dffb824409040),
  (37,127,0xc0ff1fc03000f8003ff7c1d82003fc39), (37,63,0xf0707fe007ef00fc187dff803b6),
  (6,71,0xfc007ffd8f473ffc1861ebb43bf), (6,73,0xff0fe1c019e787198dc03e73fb463c40),
  (6,95,0xffffffc09807a801aff000793107fc09), (6,99,0xff00819b07ff841fc8003e67dbd40040),
  (6,94,0xb30fc06007f8003ff3018e202ffeb9), (6,101,0xe000fe707ff843ff00f1807dffc03e6),
  (59,79,0xf1fff038f800fbc00ff0e7f82003fc19), (59,82,0x3fe7fc57fe500fff86cef803f6),
  (59,80,0xfffff03ff801278b8c003e79e144bc40), (59,103,0xff16e8f0007ae033ffc1982001f1b9),
  (59,81,0x3f00f03fc87a07fec0003e31dfc00046), (59,104,0xf01f3fe6187ae6723fc18c04b9c3bf),
  (35,83,0x39fff03ff84867fe0000fe3864c00042), (35,87,0xff3f2fc011878001adf000633907fc08),
  (35,89,0xf30fc02600f86033ffc18c003bf3b9), (35,84,0xff103ce0107ae0723fc1980419d3bf),
  (35,85,0xfffff000182385018dc02671fb06bc40), (0,96,0xff0fe1d119e785198dc03e73fb463c40),
  (0,98,0xfc407ffd87473ffc1861ebb43bf), (0,99,0xc0ff76c8f800fb002ff001f82003fc19),
  (0,97,0xfc207ff801ff0f30007dbfe03ae), (0,101,0xff1fe0f000f8e037ffc198202bffb9),
  (64,102,0xf1fff278f8007bc00ff0e7f82003fc19), (64,104,0xff00e13f0fff071fc8003e67dfd40046),
  (64,106,0xd0143fe0187be6720fdf8804d803bf), (64,103,0xff0ee09b1863871b8c003e71fb460c40),
  (64,107,0x83fe7f857fe500fff86cef803f6), (30,112,0x210fc007ff8001fff300061b3ffab9),
  (30,115,0xf48d03fcff807fe400c3e11ced00146), (30,113,0xff06e1c017ff84198c003867fbc60c40),
  (30,116,0x900e2767f878f6720fc18e04b803bf), (12,121,0xe2330fc00787b801bff301c6393ffeb9),
  (12,120,0x1fff03ff8007be6020fff98244191f7), (12,122,0x4000f0707fe007e700fc187dff803b6),
  (12,123,0x800003fe7f857fe500fff86cef803f6), (12,124,0x10ff7038f8007be0033fc1f82001fc39)]
def incidenceTable : Array (Nat) := #[
  0x3f000000000000000000000000, 0x18000003000000060000000000, 0x3000000020000180000400000, 0x3e0000000040,
  0x60000cc00000000000, 0x481000000000000000001000000000, 0x28c00002800000000000000000, 0x6000000060000000004000002,
  0x110000000000000a0000000000, 0xc000080001000000240000000000, 0x4080000100040400040, 0x4800100000000000800000,
  0x3f000000000000000000000000000000, 0x600040c00000800000000000, 0xc01000e00000000000000800000000, 0x200008000004000106,
  0x24000000e00000000004000000, 0x1000880003000000001000000000, 0xc6000180000000000001000000000, 0x1800044000000000800006,
  0x1e0000000000c00000, 0x9008000000004000000200000000040, 0x1100e000000000000000002000000000, 0x60001800000000c2000000,
  0xc0000000000040000000001c0000000, 0x50000000c18000000000, 0x900000000020000000000800000000, 0xf000000000180,
  0x5408000000000, 0x200078000000000800000000, 0xff0000000000000000000000000000, 0x60000100000000000000020000000,
  0x4000000000100384, 0x2000100000000000006020000400, 0x61000004000000000100000, 0x2f800000000000000000000,
  0x19b000000, 0xa2000000000000018000000000000000, 0xf0000000000000000000006000000000, 0x1a00000000000000a000000,
  0x6000000000000008000000101000000, 0x18000200010000000011, 0x300000000028000200000000018000, 0x10020000000802a0,
  0x3000000000000039, 0x10000000001f000, 0x30000000000000000000020003c00, 0x40000000000000400380200,
  0x900000400000000000600200000, 0x180000c00000000060000, 0x40000000000000000c00004000000c00, 0x10600000000000218000000,
  0x300018000000011040000, 0x3018000000030, 0x210000000000000000000000009000, 0x220000000014009,
  0xc00000000003000000000280000, 0x240000000000090000000000000, 0x540000000022800, 0x180000780000000000000000000,
  0x78000000000000600000000, 0xc0000000000000010800000000040000, 0x600000000002030000000000008, 0x1f0000000004000,
  0xfc0000000000000000000000000, 0xc00000800000c0000000020000]
def selectionTable : Array (List Form) := #[
  [0, 1, 2, 3], [4, 5, 6, 7, 8, 9], [10, 11, 12, 13, 14, 15], [16, 17, 18, 19, 20, 21], [22, 23, 24, 25, 26, 27], [28, 29, 30, 31, 32], [16, 17, 18, 19, 20, 21], [28, 29, 30, 31, 32],
  [33, 34, 35, 36], [37, 38, 39, 40, 41], [4, 5, 6, 7, 8, 9], [0, 1, 2, 3], [42, 43, 44, 45, 46], [0, 1, 2, 3], [10, 11, 12, 13, 14, 15], [42, 43, 44, 45, 46],
  [47, 48, 49, 50, 51, 52], [0, 1, 2, 3], [53, 54, 55, 56, 57], [58, 59, 60, 61], [62, 63, 64, 65, 66, 67], [68, 69, 70, 71, 72], [33, 34, 35, 36], [47, 48, 49, 50, 51, 52],
  [68, 69, 70, 71, 72], [16, 17, 18, 19, 20, 21], [33, 34, 35, 36], [73, 74, 75, 76, 77, 78], [47, 48, 49, 50, 51, 52], [33, 34, 35, 36], [79, 80, 81, 82, 83], [84, 85, 86, 87, 88, 89],
  [90, 91, 92, 93], [79, 80, 81, 82, 83], [94, 95, 96, 97, 98, 99], [84, 85, 86, 87, 88, 89], [79, 80, 81, 82, 83], [100, 101, 102, 103], [104, 105, 106, 107], [79, 80, 81, 82, 83],
  [104, 105, 106, 107], [94, 95, 96, 97, 98, 99], [108, 109, 110, 111, 112], [104, 105, 106, 107], [4, 5, 6, 7, 8, 9], [113, 114, 115, 116, 117], [104, 105, 106, 107], [100, 101, 102, 103],
  [113, 114, 115, 116, 117], [4, 5, 6, 7, 8, 9], [104, 105, 106, 107], [118, 119, 120, 121], [94, 95, 96, 97, 98, 99], [122, 123, 124, 125, 126], [127, 128, 129, 130, 131], [132, 133, 134, 135, 136],
  [118, 119, 120, 121], [137, 138, 139, 140, 141, 142], [47, 48, 49, 50, 51, 52], [73, 74, 75, 76, 77, 78], [143, 144, 145, 146, 147], [73, 74, 75, 76, 77, 78], [33, 34, 35, 36], [148, 149, 150, 151],
  [137, 138, 139, 140, 141, 142], [73, 74, 75, 76, 77, 78], [152, 153, 154, 155], [156, 157, 158, 159, 160], [62, 63, 64, 65, 66, 67], [161, 162, 163, 164], [28, 29, 30, 31, 32], [152, 153, 154, 155],
  [165, 166, 167, 168], [169, 170, 171, 172, 173], [127, 128, 129, 130, 131], [165, 166, 167, 168], [174, 175, 176, 177, 178], [179, 180, 181, 182, 183], [184, 185, 186, 187], [22, 23, 24, 25, 26, 27],
  [16, 17, 18, 19, 20, 21], [188, 189, 190, 191, 192, 193], [174, 175, 176, 177, 178], [165, 166, 167, 168], [188, 189, 190, 191, 192, 193], [165, 166, 167, 168], [127, 128, 129, 130, 131], [194, 195, 196, 197],
  [79, 80, 81, 82, 83], [90, 91, 92, 93], [198, 199, 200, 201, 202, 203], [179, 180, 181, 182, 183], [62, 63, 64, 65, 66, 67], [198, 199, 200, 201, 202, 203], [165, 166, 167, 168], [179, 180, 181, 182, 183],
  [198, 199, 200, 201, 202, 203], [169, 170, 171, 172, 173], [165, 166, 167, 168], [204, 205, 206, 207, 208], [188, 189, 190, 191, 192, 193], [148, 149, 150, 151], [204, 205, 206, 207, 208], [148, 149, 150, 151],
  [73, 74, 75, 76, 77, 78], [209, 210, 211, 212, 213], [214, 215, 216, 217], [218, 219, 220, 221], [222, 223, 224, 225], [226, 227, 228, 229, 230], [231, 232, 233, 234], [235, 236, 237, 238, 239],
  [240, 241, 242, 243, 244, 245], [90, 91, 92, 93], [235, 236, 237, 238, 239], [90, 91, 92, 93], [84, 85, 86, 87, 88, 89], [42, 43, 44, 45, 46], [246, 247, 248, 249, 250], [251, 252, 253, 254],
  [42, 43, 44, 45, 46], [10, 11, 12, 13, 14, 15], [246, 247, 248, 249, 250], [53, 54, 55, 56, 57], [255, 256, 257, 258], [259, 260, 261, 262, 263], [53, 54, 55, 56, 57], [259, 260, 261, 262, 263],
  [264, 265, 266, 267, 268, 269], [53, 54, 55, 56, 57], [156, 157, 158, 159, 160], [255, 256, 257, 258], [53, 54, 55, 56, 57], [62, 63, 64, 65, 66, 67], [156, 157, 158, 159, 160], [53, 54, 55, 56, 57],
  [264, 265, 266, 267, 268, 269], [58, 59, 60, 61], [270, 271, 272, 273, 274], [251, 252, 253, 254], [246, 247, 248, 249, 250], [270, 271, 272, 273, 274], [246, 247, 248, 249, 250], [275, 276, 277, 278, 279, 280],
  [68, 69, 70, 71, 72], [42, 43, 44, 45, 46], [251, 252, 253, 254], [68, 69, 70, 71, 72], [47, 48, 49, 50, 51, 52], [42, 43, 44, 45, 46], [68, 69, 70, 71, 72], [251, 252, 253, 254],
  [270, 271, 272, 273, 274], [68, 69, 70, 71, 72], [270, 271, 272, 273, 274], [16, 17, 18, 19, 20, 21], [108, 109, 110, 111, 112], [37, 38, 39, 40, 41], [281, 282, 283, 284], [108, 109, 110, 111, 112],
  [4, 5, 6, 7, 8, 9], [37, 38, 39, 40, 41], [108, 109, 110, 111, 112], [122, 123, 124, 125, 126], [94, 95, 96, 97, 98, 99], [108, 109, 110, 111, 112], [281, 282, 283, 284], [122, 123, 124, 125, 126],
  [108, 109, 110, 111, 112], [94, 95, 96, 97, 98, 99], [104, 105, 106, 107], [113, 114, 115, 116, 117], [10, 11, 12, 13, 14, 15], [4, 5, 6, 7, 8, 9], [118, 119, 120, 121], [84, 85, 86, 87, 88, 89],
  [94, 95, 96, 97, 98, 99], [118, 119, 120, 121], [132, 133, 134, 135, 136], [84, 85, 86, 87, 88, 89], [137, 138, 139, 140, 141, 142], [0, 1, 2, 3], [47, 48, 49, 50, 51, 52], [137, 138, 139, 140, 141, 142],
  [37, 38, 39, 40, 41], [0, 1, 2, 3], [143, 144, 145, 146, 147], [33, 34, 35, 36], [28, 29, 30, 31, 32], [285, 286, 287, 288, 289], [127, 128, 129, 130, 131], [169, 170, 171, 172, 173],
  [285, 286, 287, 288, 289], [132, 133, 134, 135, 136], [127, 128, 129, 130, 131], [152, 153, 154, 155], [22, 23, 24, 25, 26, 27], [156, 157, 158, 159, 160], [152, 153, 154, 155], [28, 29, 30, 31, 32],
  [22, 23, 24, 25, 26, 27], [179, 180, 181, 182, 183], [152, 153, 154, 155], [62, 63, 64, 65, 66, 67], [179, 180, 181, 182, 183], [161, 162, 163, 164], [152, 153, 154, 155], [184, 185, 186, 187],
  [16, 17, 18, 19, 20, 21], [270, 271, 272, 273, 274], [184, 185, 186, 187], [270, 271, 272, 273, 274], [275, 276, 277, 278, 279, 280], [184, 185, 186, 187], [275, 276, 277, 278, 279, 280], [290, 291, 292, 293, 294, 295],
  [231, 232, 233, 234], [264, 265, 266, 267, 268, 269], [259, 260, 261, 262, 263], [231, 232, 233, 234], [259, 260, 261, 262, 263], [290, 291, 292, 293, 294, 295], [198, 199, 200, 201, 202, 203], [62, 63, 64, 65, 66, 67],
  [58, 59, 60, 61], [214, 215, 216, 217], [10, 11, 12, 13, 14, 15], [113, 114, 115, 116, 117], [214, 215, 216, 217], [246, 247, 248, 249, 250], [10, 11, 12, 13, 14, 15], [214, 215, 216, 217],
  [113, 114, 115, 116, 117], [218, 219, 220, 221], [214, 215, 216, 217], [275, 276, 277, 278, 279, 280], [246, 247, 248, 249, 250], [296, 297, 298, 299, 300, 301], [118, 119, 120, 121], [122, 123, 124, 125, 126],
  [296, 297, 298, 299, 300, 301], [127, 128, 129, 130, 131], [118, 119, 120, 121], [296, 297, 298, 299, 300, 301], [188, 189, 190, 191, 192, 193], [127, 128, 129, 130, 131], [296, 297, 298, 299, 300, 301], [148, 149, 150, 151],
  [188, 189, 190, 191, 192, 193], [302, 303, 304, 305, 306], [28, 29, 30, 31, 32], [161, 162, 163, 164], [302, 303, 304, 305, 306], [143, 144, 145, 146, 147], [28, 29, 30, 31, 32], [302, 303, 304, 305, 306],
  [179, 180, 181, 182, 183], [174, 175, 176, 177, 178], [302, 303, 304, 305, 306], [161, 162, 163, 164], [179, 180, 181, 182, 183], [204, 205, 206, 207, 208], [302, 303, 304, 305, 306], [174, 175, 176, 177, 178],
  [204, 205, 206, 207, 208], [174, 175, 176, 177, 178], [188, 189, 190, 191, 192, 193], [204, 205, 206, 207, 208], [143, 144, 145, 146, 147], [302, 303, 304, 305, 306], [204, 205, 206, 207, 208], [73, 74, 75, 76, 77, 78],
  [143, 144, 145, 146, 147], [226, 227, 228, 229, 230], [264, 265, 266, 267, 268, 269], [231, 232, 233, 234], [226, 227, 228, 229, 230], [194, 195, 196, 197], [90, 91, 92, 93], [209, 210, 211, 212, 213],
  [275, 276, 277, 278, 279, 280], [214, 215, 216, 217], [209, 210, 211, 212, 213], [290, 291, 292, 293, 294, 295], [275, 276, 277, 278, 279, 280], [209, 210, 211, 212, 213], [231, 232, 233, 234], [290, 291, 292, 293, 294, 295],
  [307, 308, 309, 310, 311], [255, 256, 257, 258], [156, 157, 158, 159, 160], [307, 308, 309, 310, 311], [156, 157, 158, 159, 160], [22, 23, 24, 25, 26, 27], [307, 308, 309, 310, 311], [22, 23, 24, 25, 26, 27],
  [184, 185, 186, 187], [307, 308, 309, 310, 311], [290, 291, 292, 293, 294, 295], [259, 260, 261, 262, 263], [307, 308, 309, 310, 311], [259, 260, 261, 262, 263], [255, 256, 257, 258], [307, 308, 309, 310, 311],
  [184, 185, 186, 187], [290, 291, 292, 293, 294, 295], [312, 313, 314, 315, 316], [122, 123, 124, 125, 126], [281, 282, 283, 284], [312, 313, 314, 315, 316], [296, 297, 298, 299, 300, 301], [122, 123, 124, 125, 126],
  [312, 313, 314, 315, 316], [148, 149, 150, 151], [296, 297, 298, 299, 300, 301], [312, 313, 314, 315, 316], [281, 282, 283, 284], [37, 38, 39, 40, 41], [312, 313, 314, 315, 316], [37, 38, 39, 40, 41],
  [137, 138, 139, 140, 141, 142], [312, 313, 314, 315, 316], [137, 138, 139, 140, 141, 142], [148, 149, 150, 151], [222, 223, 224, 225], [231, 232, 233, 234], [209, 210, 211, 212, 213], [240, 241, 242, 243, 244, 245],
  [226, 227, 228, 229, 230], [90, 91, 92, 93], [240, 241, 242, 243, 244, 245], [264, 265, 266, 267, 268, 269], [226, 227, 228, 229, 230], [240, 241, 242, 243, 244, 245], [58, 59, 60, 61], [264, 265, 266, 267, 268, 269],
  [317, 318, 319, 320], [100, 101, 102, 103], [79, 80, 81, 82, 83], [317, 318, 319, 320], [79, 80, 81, 82, 83], [194, 195, 196, 197], [317, 318, 319, 320], [194, 195, 196, 197],
  [226, 227, 228, 229, 230], [317, 318, 319, 320], [226, 227, 228, 229, 230], [222, 223, 224, 225], [317, 318, 319, 320], [218, 219, 220, 221], [113, 114, 115, 116, 117], [317, 318, 319, 320],
  [113, 114, 115, 116, 117], [100, 101, 102, 103], [317, 318, 319, 320], [222, 223, 224, 225], [209, 210, 211, 212, 213], [317, 318, 319, 320], [209, 210, 211, 212, 213], [218, 219, 220, 221],
  [321, 322, 323, 324, 325], [58, 59, 60, 61], [240, 241, 242, 243, 244, 245], [321, 322, 323, 324, 325], [285, 286, 287, 288, 289], [169, 170, 171, 172, 173], [321, 322, 323, 324, 325], [169, 170, 171, 172, 173],
  [198, 199, 200, 201, 202, 203], [321, 322, 323, 324, 325], [198, 199, 200, 201, 202, 203], [58, 59, 60, 61], [235, 236, 237, 238, 239], [321, 322, 323, 324, 325], [240, 241, 242, 243, 244, 245], [235, 236, 237, 238, 239],
  [285, 286, 287, 288, 289], [321, 322, 323, 324, 325], [235, 236, 237, 238, 239], [84, 85, 86, 87, 88, 89], [132, 133, 134, 135, 136], [235, 236, 237, 238, 239], [132, 133, 134, 135, 136], [285, 286, 287, 288, 289]]

def formRay (g : Form) : Fin 66 := (formTable[g.val]!).1
def owner (g : Form) : Fin 128 := (formTable[g.val]!).2.1
def cover (g : Form) : Nat := (formTable[g.val]!).2.2
def incident (i : Fin 66) : Nat := incidenceTable[i.val]!
def candidates (c : Fin 128) (j : Fin 3) : List Form := selectionTable[3*c.val+j.val]!
def coverUnion : List Form → Nat
  | [] => 0
  | g :: gs => cover g ||| coverUnion gs

end OpenMath.A299896.BarData

namespace OpenMath.A299896.BarData

def low4 (t i : Fin 66) : ℤ := if t = i then 4 else 0

set_option maxRecDepth 65536 in
theorem incident_checked : ∀ (c : Fin 128) (t : Fin 3),
    (incident (activeRay c t)).testBit c.val = true := by decide +kernel

set_option maxRecDepth 65536 in
theorem cover_checked : ∀ (c : Fin 128) (j : Fin 3),
    coverUnion (candidates c j) = 2^128-1 := by decide +kernel

def majorizes (c : Fin 128) (j : Fin 3) (g : Form) : Prop :=
  formRay g = activeRay c j ∧ ∀ t : Fin 3,
    low4 (activeRay c t) (formRay g) ≤ dot (extRow4 (owner g) (formRay g)) (ray (activeRay c t))

instance : Decidable (majorizes c j g) := by unfold majorizes; infer_instance

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem sources_checked : ∀ (c : Fin 128) (j : Fin 3),
    (candidates c j).all (fun g => decide (majorizes c j g)) = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem targets_checked : ∀ (g : Form) (b : Fin 66),
    (cover g &&& incident b) = 0 ∨
    dot (extRow4 (owner g) (formRay g)) (ray b) ≤ low4 b (formRay g) := by decide +kernel

private theorem choose_cover (forms : List Form) (d : Fin 128)
    (h : (coverUnion forms).testBit d.val = true) :
    ∃ g ∈ forms, (cover g).testBit d.val = true := by
  induction forms with
  | nil => simp [coverUnion] at h
  | cons g gs ih =>
    simp only [coverUnion, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with hg | hgs
    · exact ⟨g, List.mem_cons_self, hg⟩
    · obtain ⟨f,hmem,hf⟩ := ih hgs
      exact ⟨f, List.mem_cons_of_mem _ hmem, hf⟩

theorem integral_sandwich (c : Fin 128) (j : Fin 3) (d : Fin 128) :
    ∃ k : Fin 128, (∀ t, low4 (activeRay c t) (activeRay c j) ≤
       dot (extRow4 k (activeRay c j)) (ray (activeRay c t))) ∧
       ∀ t, dot (extRow4 k (activeRay c j)) (ray (activeRay d t)) ≤ low4 (activeRay d t) (activeRay c j) := by
  have hb : (coverUnion (candidates c j)).testBit d.val = true := by
    rw [cover_checked, Nat.testBit_two_pow_sub_one]; simp
  obtain ⟨g, hmem, hd⟩ := choose_cover _ _ hb
  have h := of_decide_eq_true ((List.all_eq_true.mp (sources_checked c j)) g hmem)
  obtain ⟨hid,hup⟩ := h
  refine ⟨owner g, ?_, ?_⟩
  · simpa only [hid] using hup
  · intro t
    rcases targets_checked g (activeRay d t) with hz | good
    · have hz' := congrArg (fun n : ℕ => n.testBit d.val) hz
      simp [Nat.testBit_and, hd, incident_checked] at hz'
    · simpa only [hid] using good

theorem sandwiches : rows.Sandwiches := by
  apply rows.sandwiches_of_active
  intro c i hi d
  obtain ⟨j,rfl⟩ := mem_raySet.mp hi
  obtain ⟨k, hlo, hhi⟩ := integral_sandwich c j d
  refine ⟨k, ?_, ?_⟩
  · intro b hb
    obtain ⟨t,rfl⟩ := mem_raySet.mp hb
    have h := hlo t
    change (if activeRay c t = activeRay c j then (1 : ℚ) else 0) ≤
      (dot (extRow4 k (activeRay c j)) (ray (activeRay c t)) : ℚ) / 4
    apply (le_div_iff₀ (by norm_num : (0 : ℚ) < 4)).mpr
    unfold low4 at h
    split_ifs at h ⊢ <;> norm_num <;> exact_mod_cast h
  · intro b hb
    obtain ⟨t,rfl⟩ := mem_raySet.mp hb
    have h := hhi t
    change (dot (extRow4 k (activeRay c j)) (ray (activeRay d t)) : ℚ) / 4 ≤
      (if activeRay d t = activeRay c j then (1 : ℚ) else 0)
    apply (div_le_iff₀ (by norm_num : (0 : ℚ) < 4)).mpr
    unfold low4 at h
    split_ifs at h ⊢ <;> norm_num <;> exact_mod_cast h

end OpenMath.A299896.BarData

namespace OpenMath.A299896.BarData

def fan : RationalFan (Fin 66) (Fin 128) Vec := rows.toFan expands sandwiches

theorem model : ChartModel fan where
  ray_eq _ := rfl
  inj := activeRay_injective
  chosen p := (hasPoint_iff _ _).mpr (chart_covers p)
  on_row c p hp j := by
    rw [fan.coord_eq_row (c := c) (rows_nonneg hp)]
    change (dot (extRow4 c (activeRay c j)) p : ℚ) / 4 = _
    rw [ext_on]
  off_row c p hp i hi := by
    rw [fan.coord_eq_row (c := c) (rows_nonneg hp)]
    change (dot (extRow4 c i) p : ℚ) / 4 = 0
    simp [ext_off c i hi, dot]

theorem fold_eq_of_hasPoint {c : Fin 128} {p : Vec} (hc : hasPoint c p = true) :
    fold p = foldIn c p := model.fold_eq_foldIn hc

end OpenMath.A299896.BarData

namespace OpenMath.A299896.BarTable
open BarData

abbrev Neighbor := Fin 48 × Vec

/- Four neighbors relative to the given Systre site. -/
def moves : Array (Neighbor × Neighbor × Neighbor × Neighbor) :=
  #[
    ((1, 0, 0, 0), (2, 0, 0, 0), (3, 0, 0, 0), (4, 0, 0, 0)),
    ((0, 0, 0, 0), (2, 0, 0, 0), (5, 0, 0, 0), (6, 0, 0, 0)),
    ((0, 0, 0, 0), (1, 0, 0, 0), (7, 0, 0, 0), (8, 0, 0, 0)),
    ((0, 0, 0, 0), (9, 0, 0, 0), (10, 0, 0, 0), (11, 0, 0, 0)),
    ((0, 0, 0, 0), (6, 0, 0, 0), (8, 0, 0, 0), (12, 0, 0, 0)),
    ((1, 0, 0, 0), (13, 0, 0, 0), (14, 0, 0, 0), (15, 0, 0, 0)),
    ((1, 0, 0, 0), (4, 0, 0, 0), (8, 0, 0, 0), (16, 0, 0, 0)),
    ((2, 0, 0, 0), (17, 0, 0, 0), (18, 0, 0, 0), (19, 0, 0, 0)),
    ((2, 0, 0, 0), (4, 0, 0, 0), (6, 0, 0, 0), (20, 0, 0, 0)),
    ((3, 0, 0, 0), (10, 0, 0, 0), (21, 0, 0, 0), (22, 0, 0, 0)),
    ((3, 0, 0, 0), (9, 0, 0, 0), (23, 0, 0, 0), (24, 0, 0, 0)),
    ((3, 0, 0, 0), (22, 0, 0, 0), (24, 0, 0, 0), (25, 0, 0, 0)),
    ((4, 0, 0, 0), (26, 0, 0, 0), (27, 0, 0, 0), (28, 0, 0, 0)),
    ((5, 0, 0, 0), (29, 0, 0, 0), (30, 0, 0, 0), (31, 0, 0, 0)),
    ((5, 0, 0, 0), (15, 0, 0, 0), (29, 0, 0, 0), (32, 0, 0, 0)),
    ((5, 0, 0, 0), (14, 0, 0, 0), (30, 0, 0, 0), (33, 0, 0, 0)),
    ((6, 0, 0, 0), (34, 0, 0, 0), (35, 0, 0, 0), (36, 0, 0, 0)),
    ((7, 0, 0, 0), (18, 0, 0, 0), (37, 0, 0, 0), (38, 0, 0, 0)),
    ((7, 0, 0, 0), (17, 0, 0, 0), (39, 0, 0, 0), (40, 0, 0, 0)),
    ((7, 0, 0, 0), (38, 0, 0, 0), (40, 0, 0, 0), (41, 0, 0, 0)),
    ((8, 0, 0, 0), (42, 0, 0, 0), (43, 0, 0, 0), (44, 0, 0, 0)),
    ((9, 0, 0, 0), (32, 0, 0, 0), (43, 1, 0, 0), (44, 1, 0, 0)),
    ((9, 0, 0, 0), (11, 0, 0, 0), (24, 0, 0, 0), (38, 0, 1, 0)),
    ((10, 0, 0, 0), (34, 0, 0, 1), (35, 0, 0, 1), (39, 0, 0, 0)),
    ((10, 0, 0, 0), (11, 0, 0, 0), (22, 0, 0, 0), (30, -1, 1, 1)),
    ((11, 0, 0, 0), (31, -1, 1, 1), (41, 0, 1, 0), (45, 0, 0, 0)),
    ((12, 0, 0, 0), (27, 0, 0, 0), (33, -1, 1, 0), (35, 0, 0, 0)),
    ((12, 0, 0, 0), (26, 0, 0, 0), (37, -1, 1, 0), (43, 0, 0, 0)),
    ((12, 0, 0, 0), (33, -1, 1, 0), (37, -1, 1, 0), (45, 0, 0, 0)),
    ((13, 0, 0, 0), (14, 0, 0, 0), (30, 0, 0, 0), (40, 1, 0, -1)),
    ((13, 0, 0, 0), (15, 0, 0, 0), (24, 1, -1, -1), (29, 0, 0, 0)),
    ((13, 0, 0, 0), (25, 1, -1, -1), (41, 1, 0, -1), (46, 0, 0, 0)),
    ((14, 0, 0, 0), (21, 0, 0, 0), (42, 1, 0, 0), (44, 1, 0, 0)),
    ((15, 0, 0, 0), (26, 1, -1, 0), (28, 1, -1, 0), (37, 0, 0, 0)),
    ((16, 0, 0, 0), (23, 0, 0, -1), (39, 0, 0, -1), (46, 0, 0, 0)),
    ((16, 0, 0, 0), (23, 0, 0, -1), (26, 0, 0, 0), (36, 0, 0, 0)),
    ((16, 0, 0, 0), (35, 0, 0, 0), (39, 0, 0, -1), (42, 0, 0, 0)),
    ((17, 0, 0, 0), (27, 1, -1, 0), (28, 1, -1, 0), (33, 0, 0, 0)),
    ((17, 0, 0, 0), (19, 0, 0, 0), (22, 0, -1, 0), (40, 0, 0, 0)),
    ((18, 0, 0, 0), (23, 0, 0, 0), (34, 0, 0, 1), (36, 0, 0, 1)),
    ((18, 0, 0, 0), (19, 0, 0, 0), (29, -1, 0, 1), (38, 0, 0, 0)),
    ((19, 0, 0, 0), (25, 0, -1, 0), (31, -1, 0, 1), (47, 0, 0, 0)),
    ((20, 0, 0, 0), (32, -1, 0, 0), (36, 0, 0, 0), (43, 0, 0, 0)),
    ((20, 0, 0, 0), (21, -1, 0, 0), (27, 0, 0, 0), (42, 0, 0, 0)),
    ((20, 0, 0, 0), (21, -1, 0, 0), (32, -1, 0, 0), (47, 0, 0, 0)),
    ((25, 0, 0, 0), (28, 0, 0, 0), (46, -1, 1, 1), (47, 0, 1, 0)),
    ((31, 0, 0, 0), (34, 0, 0, 0), (45, 1, -1, -1), (47, 1, 0, -1)),
    ((41, 0, 0, 0), (44, 0, 0, 0), (45, 0, -1, 0), (46, -1, 0, 1))]

def localOK (p : Vec) (s : Fin 48) : Bool :=
  let v := distance p s
  if p = 0 ∧ s = 4 then v == 0 else
  let (a,b,c,d) := moves[s.val]!
  let cost := fun e : Neighbor => distance (p+e.2) e.1
  v == 1 + min (min (cost a) (cost b)) (min (cost c) (cost d))

def cellOK (p : Vec) : Bool := (List.finRange 48).all (localOK p)

end OpenMath.A299896.BarTable

/-! Exact verification of the oriented finite edge table and of its chart
gradient bounds against the bar net specified by OEIS A299896. -/

open OMA.S_oeis_a299896

namespace OpenMath.A299896.BarTable

open BarData


set_option maxRecDepth 10000 in
def directions (s : Fin 48) : List Neighbor :=
  let (a,b,c,d) := moves[s.val]!
  [a,b,c,d]

set_option maxRecDepth 10000 in
private abbrev Triple := ℕ × ℕ × Vec

set_option maxRecDepth 10000 in
private def reverse (e : Triple) : Triple := (e.2.1, e.1, -e.2.2)

set_option maxRecDepth 10000 in
private theorem reverse_twice (e : Triple) : reverse (reverse e) = e := by simp [reverse]

set_option maxRecDepth 10000 in
private theorem mem_reversed (l : List Triple) (e : Triple) :
    e ∈ l.map reverse ↔ reverse e ∈ l := by
  rw [List.mem_map]
  constructor
  · rintro ⟨a,ha,rfl⟩; simpa [reverse_twice] using ha
  · intro h; exact ⟨reverse e,h,reverse_twice e⟩

set_option maxRecDepth 10000 in
private def packed : List Triple := (List.finRange 48).flatMap fun s =>
  (directions s).map fun e => (s.val+1, e.1.val+1, e.2)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem checked_directions : packed.toFinset =
    (edgeOrbits ++ edgeOrbits.map reverse).toFinset := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
private theorem checked_nonloops : ∀ s : Fin 48, ∀ e ∈ directions s, e.1 ≠ s := by decide +kernel

set_option maxRecDepth 10000 in
private theorem mem_packed (s t : Fin 48) (v : Vec) :
    (s.val+1,t.val+1,v) ∈ packed ↔ (t,v) ∈ directions s := by
  simp only [packed, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map,
    Prod.mk.injEq, Nat.add_right_cancel_iff]
  constructor
  · rintro ⟨s',⟨t',v'⟩,hm,h₁,h₂,rfl⟩
    have hs : s' = s := Fin.ext h₁
    have ht : t' = t := Fin.ext h₂
    simpa [hs,ht] using hm
  · intro h
    exact ⟨s,(t,v),h,rfl,rfl,rfl⟩

/- Exact equivalence with the simple graph defined from the 96 site edges. -/
set_option maxRecDepth 10000 in
theorem adj_iff_direction (x y : Vertex) : bar.Adj x y ↔ (y.1, y.2 - x.2) ∈ directions x.1 := by
  rw [← mem_packed]
  rw [← List.mem_toFinset, checked_directions]
  simp only [List.mem_toFinset, List.mem_append, mem_reversed, reverse, neg_sub]
  change (x ≠ y ∧ _) ↔ _
  constructor
  · exact And.right
  · intro h
    refine ⟨?_,h⟩
    rintro rfl
    have hd : (x.1.val+1,x.1.val+1,x.2-x.2) ∈ packed.toFinset := by
      rw [checked_directions]
      simpa only [List.mem_toFinset, List.mem_append, mem_reversed, reverse, neg_sub] using h
    exact checked_nonloops x.1 _ ((mem_packed _ _ _).mp (List.mem_toFinset.mp hd)) rfl

set_option maxRecDepth 10000 in
def target (p : Vec) (e : Neighbor) : Vertex := (e.1, p + e.2)

set_option maxRecDepth 10000 in
theorem adj_iff_target (x y : Vertex) :
    bar.Adj x y ↔ y ∈ (directions x.1).map (target x.2) := by
  rw [adj_iff_direction, List.mem_map]
  constructor
  · intro h
    refine ⟨(y.1,y.2-x.2),h,?_⟩
    apply Prod.ext
    · rfl
    · change x.2 + (y.2 - x.2) = y.2
      abel
  · rintro ⟨⟨t,v⟩,h,rfl⟩
    simpa [target] using h

/- The 13 distinct displacement vectors used in the 192 oriented edges. -/
set_option maxRecDepth 10000 in
def edgeShifts : List Vec :=
  [(-1,0,0),(-1,0,1),(-1,1,0),(-1,1,1),(0,-1,0),(0,0,-1),(0,0,0),
   (0,0,1),(0,1,0),(1,-1,-1),(1,-1,0),(1,0,-1),(1,0,0)]

set_option maxRecDepth 10000 in
private theorem shifts_checked : ∀ s : Fin 48, ∀ e ∈ directions s, e.2 ∈ edgeShifts := by
  decide +kernel

set_option maxHeartbeats 0 in
/- For all 4,992 chart-row/displacement pairs check the candidate upper bound
at the active ray. Inactive rows vanish identically. -/
set_option maxRecDepth 10000 in
theorem gradient_table : ∀ (c : Fin 128) (j : Fin 3), ∀ e ∈ edgeShifts,
    dot (row4 c j) e ≤ 4 * (variation (activeRay c j) : ℤ) := by decide +kernel

set_option maxRecDepth 10000 in
theorem edge_displacement {x y : Vertex} (h : bar.Adj x y) : x.2 - y.2 ∈ edgeShifts :=
  shifts_checked y.1 _ ((adj_iff_direction y x).mp h.symm)

end OpenMath.A299896.BarTable

/-! A certificate for graph distances on an arbitrary simple graph, including an infinite
periodic cover. A natural-valued potential is 1-Lipschitz along edges and admits a
descending edge at every vertex other than the root. -/

namespace OpenMath.A299896

variable {V : Type*} {G : SimpleGraph V} {root : V} {D : V → ℕ}

private theorem le_walk_length_add (edge : ∀ {u v}, G.Adj u v → D u ≤ D v + 1)
    {x y : V} (p : G.Walk x y) : D x ≤ p.length + D y := by
  induction p with
  | nil => simp
  | cons h p ih =>
    have h' := edge h
    simp only [SimpleGraph.Walk.length_cons]
    omega

/- The predecessor witnesses yield a finite walk to the root of exactly the certified
length. Thus reachability need not be assumed for the graph. -/
theorem exists_walk_to_root_of_descent (zero : D root = 0)
    (predecessor : ∀ x, x ≠ root → ∃ y, G.Adj x y ∧ D x = D y + 1) (x : V) :
    ∃ p : G.Walk x root, p.length = D x := by
  suffices descend : ∀ n x, D x = n → ∃ p : G.Walk x root, p.length = n by
    exact descend (D x) x rfl
  intro n
  induction n with
  | zero =>
    intro x hx
    by_cases h : x = root
    · subst x
      exact ⟨.nil, rfl⟩
    · obtain ⟨y, _, hy⟩ := predecessor x h
      omega
  | succ n ih =>
    intro x hx
    have h : x ≠ root := fun he => by subst x; omega
    obtain ⟨y, hxy, hy⟩ := predecessor x h
    obtain ⟨p, hp⟩ := ih y (by omega)
    exact ⟨.cons hxy p, by simp [hp]⟩

/- A finite-valued Bellman potential with zero at the root equals the extended graph
distance. Descent implies strict positivity away from the root. -/
theorem edist_eq_of_bellman (zero : D root = 0)
    (edge : ∀ {u v}, G.Adj u v → D u ≤ D v + 1)
    (predecessor : ∀ x, x ≠ root → ∃ y, G.Adj x y ∧ D x = D y + 1) (x : V) :
    G.edist root x = D x := by
  obtain ⟨p, hp⟩ := exists_walk_to_root_of_descent zero predecessor x
  have reachable : G.Reachable x root := ⟨p⟩
  obtain ⟨q, hq⟩ := reachable.exists_walk_length_eq_dist
  have upper := SimpleGraph.dist_le p
  have lower := le_walk_length_add edge q
  have exactDistance : G.dist x root = D x := by omega
  rw [SimpleGraph.edist_comm, ← reachable.coe_dist_eq_edist, exactDistance]

/- Natural-number version of the same certificate. -/
theorem dist_eq_of_bellman (zero : D root = 0)
    (edge : ∀ {u v}, G.Adj u v → D u ≤ D v + 1)
    (predecessor : ∀ x, x ≠ root → ∃ y, G.Adj x y ∧ D x = D y + 1) (x : V) :
    G.dist root x = D x := by
  simp [SimpleGraph.dist, edist_eq_of_bellman zero edge predecessor x]

/- The two local graph checks needed at a vertex. -/
def BellmanAt (G : SimpleGraph V) (root : V) (D : V → ℕ) (x : V) : Prop :=
  (∀ y, G.Adj x y → D x ≤ D y + 1) ∧
    (x ≠ root → ∃ y, G.Adj x y ∧ D x = D y + 1)

/- It is enough to check a core if every vertex outside can be shifted to lower
rank with the same additive cost on that vertex and every neighbor. The shift is
a permutation so the neighbor giving equality can be pulled back. This is the
general step used when subtracting a ray of the periodic fan. -/
theorem edist_eq_of_bellman_core (core : V → Prop) (rank : V → ℕ)
    (zero : D root = 0) (checked : ∀ x, core x → BellmanAt G root D x)
    (reduce : ∀ x, ¬ core x → ∃ (shift : V ≃ V) (k : ℕ),
      rank (shift x) < rank x ∧ shift x ≠ root ∧
      D x = D (shift x) + k ∧
      (∀ y, G.Adj x y ↔ G.Adj (shift x) (shift y)) ∧
      (∀ y, G.Adj x y → D y = D (shift y) + k)) (x : V) :
    G.edist root x = D x := by
  have every : ∀ v, BellmanAt G root D v := by
    intro v
    induction v using (measure rank).wf.induction with
    | h v ih =>
      by_cases hcore : core v
      · exact checked v hcore
      obtain ⟨shift, k, hlt, hnr, hv, hadj, hcost⟩ := reduce v hcore
      obtain ⟨hedge, hdown⟩ := ih (shift v) hlt
      constructor
      · intro w hw
        have h1 := hedge (shift w) ((hadj w).mp hw)
        have h2 := hcost w hw
        omega
      · intro _
        obtain ⟨w, hw, heq⟩ := hdown hnr
        have he : G.Adj v (shift.symm w) := (hadj _).mpr (by simpa using hw)
        refine ⟨shift.symm w, he, ?_⟩
        have hc := hcost _ he
        rw [shift.apply_symm_apply] at hc
        omega
  exact edist_eq_of_bellman zero (fun {u v} h => (every u).1 v h)
    (fun v => (every v).2) x

end OpenMath.A299896

/-! Verification that the four-entry move table is exactly the official bar
net, and lifting its executable Bellman test through the fan. -/

open OMA.S_oeis_a299896

namespace OpenMath.A299896.BarTable

open BarData


set_option maxRecDepth 10000 in
def vertexValue (x : Vertex) : ℕ := distance x.2 x.1

set_option maxRecDepth 10000 in
private theorem zero_of_local {x : Vertex} (he : x = origin)
    (h : localOK x.2 x.1 = true) : vertexValue x = 0 := by
  subst x
  simpa [localOK, vertexValue, origin] using h

/- The executable minimum equation implies the two pointwise obligations of
the graph-distance certificate, including the boundary condition at the root. -/
set_option maxRecDepth 10000 in
theorem bellmanAt_of_localOK (x : Vertex) (h : localOK x.2 x.1 = true) :
    BellmanAt bar origin vertexValue x := by
  by_cases hr : x = origin
  · have hz := zero_of_local hr h
    exact ⟨fun _ _ => hz.le.trans (Nat.zero_le _), fun hn => (hn hr).elim⟩
  have hnr : ¬ (x.2 = 0 ∧ x.1 = 4) := by
    rintro ⟨h₁,h₂⟩; exact hr (Prod.ext h₂ h₁)
  generalize ht : moves[x.1.val]! = quad
  obtain ⟨a,b,c,d⟩ := quad
  have hd : directions x.1 = [a,b,c,d] := by simp [directions, ht]
  let f (e : Neighbor) := vertexValue (target x.2 e)
  have hh : vertexValue x = 1 + min (min (f a) (f b)) (min (f c) (f d)) := by
    simpa only [localOK, if_neg hnr, ht, beq_iff_eq, vertexValue, f, target] using h
  have he (e : Neighbor) (hm : e ∈ [a,b,c,d]) : bar.Adj x (target x.2 e) := by
    apply (adj_iff_target _ _).mpr
    exact List.mem_map.mpr ⟨e, hd ▸ hm, rfl⟩
  constructor
  · intro y hy
    obtain ⟨e,hm,rfl⟩ := List.mem_map.mp ((adj_iff_target _ _).mp hy)
    rw [hd] at hm
    change vertexValue x ≤ f e + 1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl <;> omega
  · intro _
    have hx : vertexValue x = f a + 1 ∨ vertexValue x = f b + 1 ∨
        vertexValue x = f c + 1 ∨ vertexValue x = f d + 1 := by omega
    rcases hx with ha | hb | hc | hd'
    · exact ⟨_, he a (by simp), ha⟩
    · exact ⟨_, he b (by simp), hb⟩
    · exact ⟨_, he c (by simp), hc⟩
    · exact ⟨_, he d (by simp), hd'⟩

/- The packed certificate supplies one Boolean per cell, covering all 48
labels. The infinite graph theorem needs only this finite core and the
gradient inequalities (one check for each chart row and edge displacement). -/
set_option maxRecDepth 10000 in
theorem edist_eq_distance_of_coreAt
    (F : RationalFan (Fin 66) (Fin 128) Vec) (M : ChartModel F) (L : ℕ) (hL : 2 ≤ L)
    (variation_bound : ∀ x y : Vertex, bar.Adj x y → ∀ i,
      F.coord x.2 i - F.coord y.2 i ≤ variation i)
    (checked : ∀ p, F.coreAt L (fun i => variation i) p → cellOK p = true) (x : Vertex) :
    bar.edist origin x = distance x.2 x.1 := by
  have local_of_checked (y : Vertex) (hy : F.coreAt L (fun i => variation i) y.2) :
      localOK y.2 y.1 = true := by
    have hh := checked y.2 hy
    have all := List.all_eq_true.mp hh
    exact all _ (List.mem_finRange y.1)
  have root_core : F.coreAt L (fun i => variation i) origin.2 := by
    intro i
    change F.coord 0 i ≤ (L : ℚ) + (variation i : ℕ)
    rw [F.coord_zero]
    positivity
  change bar.edist origin x = vertexValue x
  refine edist_eq_of_bellman_core (fun y : Vertex => F.coreAt L (fun i => variation i) y.2)
    (fun y => F.rank y.2) (zero_of_local rfl (local_of_checked _ root_core))
    (fun y hy => bellmanAt_of_localOK y (local_of_checked y hy)) ?_ x
  intro y hy
  have reduce := F.reduce_outside_coreAt bar (4 : Fin 48) 2 L hL (by omega) (fun i => (variation i : ℚ))
    (fun i => Nat.cast_nonneg _) length (fun t q => anchorDist q t)
    (fun a b v => RationalFan.periodic_fromRel
      (fun (s t : Fin 48) w => (s.val+1,t.val+1,w) ∈ edgeOrbits) a b v) variation_bound y hy
  have origin_pair : origin = ((4 : Fin 48), (0 : Vec)) := by decide +kernel
  simpa only [vertexValue, M.value_eq_distance, origin_pair] using reduce

set_option maxRecDepth 10000 in
theorem edist_eq_distance_of_core
    (F : RationalFan (Fin 66) (Fin 128) Vec) (M : ChartModel F)
    (variation_bound : ∀ x y : Vertex, bar.Adj x y → ∀ i,
      F.coord x.2 i - F.coord y.2 i ≤ variation i)
    (checked : ∀ p, (fold p).2.2 = true → cellOK p = true) (x : Vertex) :
    bar.edist origin x = distance x.2 x.1 := by
  apply edist_eq_distance_of_coreAt F M 3 (by decide) variation_bound _ x
  intro p hp
  apply checked p
  apply (M.core_iff_fold p).mp
  simpa only [RationalFan.coreAt, RationalFan.core, Nat.cast_ofNat,
    show (2 : ℚ) + 1 = 3 by norm_num] using hp

set_option maxRecDepth 10000 in
theorem edge_coordinate_drop (x y : Vertex) (h : bar.Adj x y) (i : Fin 66) :
    fan.coord x.2 i - fan.coord y.2 i ≤ variation i := by
  apply rows.edge_drop_le expands sandwiches
  intro c
  change (dot (extRow4 c i) (x.2-y.2) : ℚ)/4 ≤ (variation i : ℚ)
  by_cases hi : ∃ j, activeRay c j = i
  · obtain ⟨j,rfl⟩ := hi
    rw [ext_on, div_le_iff₀ (by norm_num : (0 : ℚ) < 4), mul_comm]
    exact_mod_cast gradient_table c j _ (edge_displacement h)
  · push Not at hi
    simp [ext_off c i hi, dot]

/- Once the 28,696 core cells have passed the Boolean check, the values in
the compressed anchor table give the exact graph distance at every vertex. -/
set_option maxRecDepth 10000 in
theorem edist_eq_distance
    (checked : ∀ p, (fold p).2.2 = true → cellOK p = true) (x : Vertex) :
    bar.edist origin x = distance x.2 x.1 :=
  edist_eq_distance_of_core fan model edge_coordinate_drop checked x

end OpenMath.A299896.BarTable

namespace OpenMath.A299896.Quick

open BarData FastBarTable

def locate (p : Vec) : Fin 128 :=
  (if 0 ≤ dot (-1, 0, 0) p then (if 0 ≤ dot (0, -1, 1) p then (if 0 ≤ dot (0, -1, 0) p then (if 0 ≤ dot (-1, 0, -1) p then (if 0 ≤ dot (0, 0, -1) p then (if 0 ≤ dot (-1, 1, 1) p then 70 else (if 0 ≤ dot (-1, -1, 3) p then (if 0 ≤ dot (-1, 1, -3) p then 47 else 78) else 46)) else (if 0 ≤ dot (-1, 1, 0) p then (if 0 ≤ dot (-1, -1, -2) p then (if 0 ≤ dot (-1, 1, -2) p then 71 else 94) else 95) else 93)) else (if 0 ≤ dot (-1, -1, -1) p then (if 0 ≤ dot (0, -1, -1) p then (if 0 ≤ dot (-2, -1, -3) p then 35 else 119) else (if 0 ≤ dot (-2, 1, -1) p then 108 else 118)) else (if 0 ≤ dot (-2, -1, -1) p then (if 0 ≤ dot (-2, 1, -1) p then 36 else 115) else (if 0 ≤ dot (-2, -3, -1) p then 114 else 92)))) else (if 0 ≤ dot (-1, 0, -1) p then (if 0 ≤ dot (-1, -1, -1) p then (if 0 ≤ dot (-1, -4, 0) p then (if 0 ≤ dot (-1, -2, -2) p then 101 else (if 0 ≤ dot (-1, 2, -2) p then 99 else 73)) else 100) else (if 0 ≤ dot (-1, 2, -2) p then (if 0 ≤ dot (-3, -2, -2) p then (if 0 ≤ dot (-3, 0, -4) p then 41 else 42) else 45) else 72)) else (if 0 ≤ dot (-1, -1, 0) p then (if 0 ≤ dot (-2, 0, -1) p then (if 0 ≤ dot (0, -2, 1) p then (if 0 ≤ dot (-2, -2, -1) p then 91 else 110) else 111) else 109) else (if 0 ≤ dot (-3, -1, -1) p then 120 else (if 0 ≤ dot (-1, -3, 1) p then 37 else (if 0 ≤ dot (-3, -3, 1) p then 124 else 125)))))) else (if 0 ≤ dot (0, 0, -1) p then (if 0 ≤ dot (-1, -1, 0) p then (if 0 ≤ dot (0, -1, 0) p then (if 0 ≤ dot (-1, 1, 1) p then 69 else (if 0 ≤ dot (-1, -3, 1) p then (if 0 ≤ dot (-1, 3, -1) p then 51 else 50) else 8)) else (if 0 ≤ dot (-1, 0, 1) p then (if 0 ≤ dot (-1, -2, -1) p then (if 0 ≤ dot (-1, -2, 1) p then 26 else 1) else 66) else 2)) else (if 0 ≤ dot (-1, -1, -1) p then (if 0 ≤ dot (0, -1, -1) p then (if 0 ≤ dot (-2, -3, -1) p then 62 else 84) else (if 0 ≤ dot (-2, -1, 1) p then 23 else 83)) else (if 0 ≤ dot (-2, -1, -1) p then (if 0 ≤ dot (-2, -1, 1) p then 68 else 86) else (if 0 ≤ dot (-2, -1, -3) p then 85 else 25)))) else (if 0 ≤ dot (-1, -1, 0) p then (if 0 ≤ dot (-1, -1, -1) p then (if 0 ≤ dot (-1, -2, -2) p then 98 else (if 0 ≤ dot (-1, -2, 2) p then (if 0 ≤ dot (-1, 0, -4) p then 97 else 96) else 65)) else (if 0 ≤ dot (-1, -2, 2) p then (if 0 ≤ dot (-3, -4, 0) p then 43 else (if 0 ≤ dot (-3, -2, -2) p then 44 else 6)) else 22)) else (if 0 ≤ dot (-1, 0, -1) p then (if 0 ≤ dot (-2, -1, 0) p then (if 0 ≤ dot (0, -1, 2) p then 74 else (if 0 ≤ dot (-2, -1, -2) p then 67 else 30)) else 31) else (if 0 ≤ dot (-3, -1, -1) p then 123 else (if 0 ≤ dot (-1, 1, -3) p then 32 else (if 0 ≤ dot (-3, 1, -3) p then 122 else 121))))))) else (if 0 ≤ dot (0, -1, 1) p then (if 0 ≤ dot (0, 0, -1) p then (if 0 ≤ dot (-1, -1, 0) p then (if 0 ≤ dot (-1, 0, -1) p then (if 0 ≤ dot (-3, -1, -1) p then (if 0 ≤ dot (-1, 1, -3) p then (if 0 ≤ dot (-3, 1, -3) p then 39 else 40) else 76) else 4) else (if 0 ≤ dot (-2, -1, 0) p then 75 else (if 0 ≤ dot (0, -1, 2) p then (if 0 ≤ dot (-2, -1, -2) p then 57 else 16) else 0))) else (if 0 ≤ dot (-1, -1, -1) p then (if 0 ≤ dot (-1, -2, 2) p then 14 else (if 0 ≤ dot (-3, -4, 0) p then (if 0 ≤ dot (-3, -2, -2) p then 3 else 53) else 52)) else (if 0 ≤ dot (-1, -2, -2) p then (if 0 ≤ dot (-1, -2, 2) p then 56 else (if 0 ≤ dot (-1, 0, -4) p then 55 else 54)) else 17))) else (if 0 ≤ dot (-1, -1, 0) p then (if 0 ≤ dot (-1, -1, -1) p then (if 0 ≤ dot (-2, -1, -1) p then (if 0 ≤ dot (-2, -1, -3) p then 77 else 116) else (if 0 ≤ dot (-2, -1, 1) p then 117 else 15)) else (if 0 ≤ dot (0, -1, -1) p then (if 0 ≤ dot (-2, -1, 1) p then 112 else 12) else (if 0 ≤ dot (-2, -3, -1) p then 113 else 29))) else (if 0 ≤ dot (0, -1, 0) p then (if 0 ≤ dot (-1, 0, 1) p then 10 else (if 0 ≤ dot (-1, -2, -1) p then 13 else (if 0 ≤ dot (-1, -2, 1) p then 11 else 58))) else (if 0 ≤ dot (-1, 1, 1) p then (if 0 ≤ dot (-1, -3, 1) p then 38 else (if 0 ≤ dot (-1, 3, -1) p then 127 else 126)) else 59)))) else (if 0 ≤ dot (0, -1, 0) p then (if 0 ≤ dot (-1, 0, -1) p then (if 0 ≤ dot (-1, -1, 0) p then (if 0 ≤ dot (-3, -1, -1) p then (if 0 ≤ dot (-1, -3, 1) p then (if 0 ≤ dot (-3, -3, 1) p then 48 else 49) else 7) else 5) else (if 0 ≤ dot (-2, 0, -1) p then 9 else (if 0 ≤ dot (0, -2, 1) p then 60 else (if 0 ≤ dot (-2, -2, -1) p then 19 else 21)))) else (if 0 ≤ dot (-1, -1, -1) p then (if 0 ≤ dot (-1, 2, -2) p then 107 else (if 0 ≤ dot (-3, -2, -2) p then 61 else (if 0 ≤ dot (-3, 0, -4) p then 106 else 105))) else (if 0 ≤ dot (-1, -4, 0) p then 102 else (if 0 ≤ dot (-1, -2, -2) p then (if 0 ≤ dot (-1, 2, -2) p then 104 else 103) else 79)))) else (if 0 ≤ dot (-1, 0, -1) p then (if 0 ≤ dot (-1, -1, -1) p then (if 0 ≤ dot (-2, 1, -1) p then (if 0 ≤ dot (0, -3, -1) p then (if 0 ≤ dot (-2, -3, -1) p then 20 else 90) else 89) else 34) else (if 0 ≤ dot (-2, 1, -1) p then (if 0 ≤ dot (-2, -1, -3) p then (if 0 ≤ dot (-4, -1, -3) p then 87 else 88) else 27) else 33)) else (if 0 ≤ dot (0, 0, -1) p then (if 0 ≤ dot (-1, 1, 0) p then 28 else (if 0 ≤ dot (-1, -1, -2) p then 82 else (if 0 ≤ dot (-1, 1, -2) p then 81 else 80))) else (if 0 ≤ dot (-1, 1, -1) p then (if 0 ≤ dot (-1, 1, -3) p then 24 else 63) else (if 0 ≤ dot (-1, 1, 1) p then 64 else 18)))))))

structure Axis where
  normal : Vec
  ray : Vec
  len : ℕ
  bound : ℕ
  deriving DecidableEq, Inhabited

abbrev Model := Axis × Axis × Axis

private def model0 (n : ℕ) : Model :=
  match n%8 with
  | 0 => (⟨(0, 4, -8), (1, -1, -1), 8, 6⟩, ⟨(4, 0, 4), (2, -2, -1), 14, 5⟩, ⟨(-4, -4, 0), (1, -2, -1), 14, 5⟩)
  | 1 => (⟨(-2, -4, -2), (-1, 0, -1), 14, 5⟩, ⟨(-2, 0, 2), (-2, 1, 0), 14, 5⟩, ⟨(2, 4, -2), (-1, 1, -1), 14, 4⟩)
  | 2 => (⟨(-4, -4, 0), (-1, 0, -1), 14, 5⟩, ⟨(0, 4, 0), (-1, 1, -1), 14, 4⟩, ⟨(4, 0, -4), (0, 0, -1), 8, 6⟩)
  | 3 => (⟨(4, 4, 0), (4, -3, -3), 26, 4⟩, ⟨(0, -4, 4), (2, -2, -1), 14, 5⟩, ⟨(-12, -8, -8), (1, -1, -1), 8, 6⟩)
  | 4 => (⟨(-4, 0, -4), (2, -3, -3), 26, 4⟩, ⟨(12, 4, 4), (1, -1, -1), 8, 6⟩, ⟨(0, -4, 4), (1, -2, -1), 14, 5⟩)
  | 5 => (⟨(-4, -4, 0), (2, -3, -3), 26, 4⟩, ⟨(0, 4, -4), (1, -1, -2), 14, 5⟩, ⟨(12, 4, 4), (1, -1, -1), 8, 6⟩)
  | 6 => (⟨(-4, -4, 0), (-4, 3, 3), 26, 4⟩, ⟨(12, 8, 8), (-1, 1, 1), 8, 6⟩, ⟨(0, 4, -4), (-2, 2, 1), 14, 5⟩)
  | _ => (⟨(-4, -4, 0), (0, -1, -3), 26, 4⟩, ⟨(4, 12, -4), (0, 0, -1), 8, 6⟩, ⟨(4, 0, 0), (1, -1, -2), 14, 5⟩)

private def model1 (n : ℕ) : Model :=
  match n%8 with
  | 0 => (⟨(0, -4, 0), (0, -1, -3), 26, 4⟩, ⟨(-4, 0, 0), (-1, 0, -1), 14, 5⟩, ⟨(4, 12, -4), (0, 0, -1), 8, 6⟩)
  | 1 => (⟨(4, 4, 0), (1, 0, -2), 14, 5⟩, ⟨(0, -4, 0), (1, -1, -2), 14, 5⟩, ⟨(-8, 0, -4), (0, 0, -1), 8, 6⟩)
  | 2 => (⟨(0, -4, 0), (1, -1, 1), 14, 4⟩, ⟨(4, 4, 0), (1, 0, 1), 14, 5⟩, ⟨(-4, 0, 4), (0, 0, 1), 8, 6⟩)
  | 3 => (⟨(-2, -4, 2), (1, -1, 1), 14, 4⟩, ⟨(2, 0, -2), (2, -1, 0), 14, 5⟩, ⟨(2, 4, 2), (1, 0, 1), 14, 5⟩)
  | 4 => (⟨(4, 4, 4), (1, -1, 1), 14, 4⟩, ⟨(-4, -4, 0), (2, -3, 1), 26, 4⟩, ⟨(8, 4, -4), (1, -1, 0), 8, 6⟩)
  | 5 => (⟨(0, 0, 4), (1, -1, 1), 14, 4⟩, ⟨(-4, -8, -4), (1, -1, 0), 8, 6⟩, ⟨(4, 4, 0), (2, -1, 0), 14, 5⟩)
  | 6 => (⟨(4, 4, 0), (4, -3, -1), 26, 4⟩, ⟨(-4, -8, 8), (1, -1, 0), 8, 6⟩, ⟨(-4, -4, -4), (2, -2, -1), 14, 5⟩)
  | _ => (⟨(-4, -4, -4), (1, -2, 0), 14, 4⟩, ⟨(8, 4, -4), (1, -1, 0), 8, 6⟩, ⟨(0, 0, 4), (2, -3, 1), 26, 4⟩)

private def model2 (n : ℕ) : Model :=
  match n%8 with
  | 0 => (⟨(-4, -4, 0), (1, -2, 0), 14, 4⟩, ⟨(0, 0, -4), (2, -2, -1), 14, 5⟩, ⟨(8, 4, 8), (1, -1, 0), 8, 6⟩)
  | 1 => (⟨(4, 8, 8), (1, 0, 0), 8, 6⟩, ⟨(0, -4, 4), (2, -1, 0), 14, 5⟩, ⟨(0, 0, -4), (4, -1, -1), 26, 4⟩)
  | 2 => (⟨(0, 4, -4), (1, 1, 0), 14, 4⟩, ⟨(0, 0, 4), (2, 1, 1), 26, 4⟩, ⟨(4, -4, -4), (1, 0, 0), 8, 6⟩)
  | 3 => (⟨(4, 0, 2), (2, -1, -2), 14, 5⟩, ⟨(-4, -4, -2), (1, -1, -2), 14, 5⟩, ⟨(0, 4, -2), (1, 0, -2), 14, 5⟩)
  | 4 => (⟨(0, 4, 0), (0, 1, -3), 26, 4⟩, ⟨(4, 0, 0), (1, 0, -2), 14, 5⟩, ⟨(-8, -12, -4), (0, 0, -1), 8, 6⟩)
  | 5 => (⟨(8, 8, 4), (1, 0, -1), 8, 6⟩, ⟨(0, -4, 0), (2, -1, -2), 14, 5⟩, ⟨(-4, 0, -4), (1, 0, -2), 14, 5⟩)
  | 6 => (⟨(4, 8, -8), (-1, 1, 0), 8, 6⟩, ⟨(-4, -4, 0), (-4, 3, 1), 26, 4⟩, ⟨(4, 4, 4), (-2, 2, 1), 14, 5⟩)
  | _ => (⟨(4, 4, 0), (-2, 3, -1), 26, 4⟩, ⟨(-4, -4, -4), (-1, 1, -1), 14, 4⟩, ⟨(-8, -4, 4), (-1, 1, 0), 8, 6⟩)

private def model3 (n : ℕ) : Model :=
  match n%8 with
  | 0 => (⟨(-4, 4, -12), (0, 1, 0), 8, 6⟩, ⟨(0, 0, 4), (0, 3, 1), 26, 4⟩, ⟨(4, 0, 0), (1, 1, 0), 14, 4⟩)
  | 1 => (⟨(8, 4, 12), (0, 1, 0), 8, 6⟩, ⟨(0, 0, -4), (0, 3, -1), 26, 4⟩, ⟨(-4, 0, 0), (-1, 2, 0), 14, 4⟩)
  | 2 => (⟨(-4, -8, 4), (-1, 0, 0), 8, 6⟩, ⟨(0, 4, 0), (-2, 1, 0), 14, 5⟩, ⟨(0, 0, -4), (-1, 0, -1), 14, 5⟩)
  | 3 => (⟨(4, 0, 0), (1, 1, -1), 14, 5⟩, ⟨(-4, 0, -4), (0, 3, -1), 26, 4⟩, ⟨(8, 4, 12), (0, 1, 0), 8, 6⟩)
  | 4 => (⟨(0, 0, -4), (1, 1, -1), 14, 5⟩, ⟨(-4, 4, 0), (0, 1, 0), 8, 6⟩, ⟨(4, 0, 4), (1, 1, 0), 14, 4⟩)
  | 5 => (⟨(-4, -4, 0), (0, -1, 3), 26, 4⟩, ⟨(4, 0, 0), (1, -1, 1), 14, 4⟩, ⟨(8, 12, 4), (0, 0, 1), 8, 6⟩)
  | 6 => (⟨(4, 2, 4), (-1, 2, 1), 14, 5⟩, ⟨(0, 2, -4), (-1, 2, 0), 14, 4⟩, ⟨(-4, -2, 0), (-2, 2, 1), 14, 5⟩)
  | _ => (⟨(0, 0, 4), (-1, 2, 1), 14, 5⟩, ⟨(8, 4, 0), (0, 1, 0), 8, 6⟩, ⟨(-4, 0, -4), (-1, 2, 0), 14, 4⟩)

private def model4 (n : ℕ) : Model :=
  match n%8 with
  | 0 => (⟨(-4, 0, 0), (-1, 2, 1), 14, 5⟩, ⟨(4, 0, 4), (0, 3, 1), 26, 4⟩, ⟨(-4, 4, -12), (0, 1, 0), 8, 6⟩)
  | 1 => (⟨(-4, 0, -4), (2, 1, -3), 26, 4⟩, ⟨(4, 4, 4), (1, 1, -1), 14, 5⟩, ⟨(8, -4, 4), (1, 0, -1), 8, 6⟩)
  | 2 => (⟨(0, 4, 0), (2, 1, -3), 26, 4⟩, ⟨(8, -4, 4), (1, 0, -1), 8, 6⟩, ⟨(-4, -4, -4), (1, 0, -2), 14, 5⟩)
  | 3 => (⟨(-4, 0, 0), (-1, -1, 1), 14, 4⟩, ⟨(-8, -4, -12), (0, -1, 0), 8, 6⟩, ⟨(4, 0, 4), (0, -3, 1), 26, 4⟩)
  | 4 => (⟨(0, -4, 0), (-2, -1, 3), 26, 4⟩, ⟨(4, 4, 4), (-1, 0, 2), 14, 4⟩, ⟨(-8, 4, -4), (-1, 0, 1), 8, 6⟩)
  | 5 => (⟨(4, 4, 0), (0, 1, 3), 26, 4⟩, ⟨(-4, 0, 0), (-1, 1, 2), 14, 5⟩, ⟨(-4, -12, 4), (0, 0, 1), 8, 6⟩)
  | 6 => (⟨(0, 4, 0), (0, 1, 3), 26, 4⟩, ⟨(-4, -12, 4), (0, 0, 1), 8, 6⟩, ⟨(4, 0, 0), (1, 0, 1), 14, 5⟩)
  | _ => (⟨(2, 0, 0), (2, -3, -3), 26, 4⟩, ⟨(0, -2, 2), (0, -3, -1), 26, 4⟩, ⟨(-6, 2, -6), (0, -1, -1), 12, 5⟩)

private def model5 (n : ℕ) : Model :=
  match n%8 with
  | 0 => (⟨(-1, 1, -3), (2, -3, -3), 26, 4⟩, ⟨(6, -2, 6), (1, -2, -1), 14, 5⟩, ⟨(-3, -1, -1), (0, -3, -1), 26, 4⟩)
  | 1 => (⟨(2, 2, 2), (-4, 3, 3), 26, 4⟩, ⟨(-6, 0, -8), (-2, 1, 1), 12, 5⟩, ⟨(0, -2, 2), (-4, 1, 3), 26, 4⟩)
  | 2 => (⟨(-1, 2, -2), (-4, 3, 3), 26, 4⟩, ⟨(-3, -2, -2), (-4, 1, 3), 26, 4⟩, ⟨(6, 0, 8), (-2, 1, 2), 14, 5⟩)
  | 3 => (⟨(2, 2, 2), (-4, 3, 3), 26, 4⟩, ⟨(0, 2, -2), (-4, 3, 1), 26, 4⟩, ⟨(-6, -8, 0), (-2, 1, 1), 12, 5⟩)
  | 4 => (⟨(-1, -2, 2), (-4, 3, 3), 26, 4⟩, ⟨(6, 8, 0), (-2, 2, 1), 14, 5⟩, ⟨(-3, -2, -2), (-4, 3, 1), 26, 4⟩)
  | 5 => (⟨(-4, 0, -4), (-4, 3, 3), 26, 4⟩, ⟨(0, -4, 4), (-2, 1, 2), 14, 5⟩, ⟨(12, 8, 8), (-1, 1, 1), 8, 6⟩)
  | 6 => (⟨(-2, 0, 0), (-2, -1, -1), 26, 4⟩, ⟨(2, 2, -6), (0, -1, -1), 12, 5⟩, ⟨(0, -2, 2), (0, -3, -1), 26, 4⟩)
  | _ => (⟨(-1, 1, -3), (-2, -1, -1), 26, 4⟩, ⟨(1, -1, -1), (0, -3, -1), 26, 4⟩, ⟨(-2, -2, 6), (-1, -1, 0), 14, 5⟩)

private def model6 (n : ℕ) : Model :=
  match n%8 with
  | 0 => (⟨(0, 2, -2), (0, -1, -3), 26, 4⟩, ⟨(2, 0, 0), (2, -3, -3), 26, 4⟩, ⟨(-6, -6, 2), (0, -1, -1), 12, 5⟩)
  | 1 => (⟨(-3, -1, -1), (0, -1, -3), 26, 4⟩, ⟨(6, 6, -2), (1, -1, -2), 14, 5⟩, ⟨(-1, -3, 1), (2, -3, -3), 26, 4⟩)
  | 2 => (⟨(0, 2, -2), (0, -1, -3), 26, 4⟩, ⟨(2, -6, 2), (0, -1, -1), 12, 5⟩, ⟨(-2, 0, 0), (-2, -1, -1), 26, 4⟩)
  | 3 => (⟨(1, -1, -1), (0, -1, -3), 26, 4⟩, ⟨(-1, -3, 1), (-2, -1, -1), 26, 4⟩, ⟨(-2, 6, -2), (-1, 0, -1), 14, 5⟩)
  | 4 => (⟨(0, -2, 2), (4, -3, -1), 26, 4⟩, ⟨(-2, -2, -2), (4, -3, -3), 26, 4⟩, ⟨(6, 8, 0), (2, -1, -1), 12, 5⟩)
  | 5 => (⟨(3, 2, 2), (4, -3, -1), 26, 4⟩, ⟨(-6, -8, 0), (2, -2, -1), 14, 5⟩, ⟨(1, 2, -2), (4, -3, -3), 26, 4⟩)
  | 6 => (⟨(-1, -2, -2), (4, -3, -1), 26, 4⟩, ⟨(1, 2, -2), (4, -1, -1), 26, 4⟩, ⟨(2, 0, 8), (2, -1, 0), 14, 5⟩)
  | _ => (⟨(0, -2, 2), (4, -3, -1), 26, 4⟩, ⟨(-2, 0, -8), (2, -1, -1), 12, 5⟩, ⟨(2, 2, 2), (4, -1, -1), 26, 4⟩)

private def model7 (n : ℕ) : Model :=
  match n%8 with
  | 0 => (⟨(0, 0, -4), (4, -3, -1), 26, 4⟩, ⟨(4, 4, 4), (2, -1, 0), 14, 5⟩, ⟨(-4, -8, 8), (1, -1, 0), 8, 6⟩)
  | 1 => (⟨(0, -2, 4), (1, -2, 0), 14, 4⟩, ⟨(-4, -2, -4), (1, -2, -1), 14, 5⟩, ⟨(4, 2, 0), (2, -2, -1), 14, 5⟩)
  | 2 => (⟨(4, 8, -4), (1, 0, 0), 8, 6⟩, ⟨(0, 0, 4), (1, 0, 1), 14, 5⟩, ⟨(0, -4, 0), (2, -1, 0), 14, 5⟩)
  | 3 => (⟨(4, -4, -4), (1, 0, 0), 8, 6⟩, ⟨(0, 4, 0), (2, 1, 1), 26, 4⟩, ⟨(0, -4, 4), (1, 0, 1), 14, 5⟩)
  | 4 => (⟨(4, 4, 0), (2, -1, -2), 14, 5⟩, ⟨(0, -8, 4), (1, -1, -1), 8, 6⟩, ⟨(-4, 0, -4), (1, -1, -2), 14, 5⟩)
  | 5 => (⟨(0, 4, -4), (2, -1, -2), 14, 5⟩, ⟨(4, 0, 4), (4, -3, -3), 26, 4⟩, ⟨(-12, -8, -8), (1, -1, -1), 8, 6⟩)
  | 6 => (⟨(4, 4, 0), (0, 1, -3), 26, 4⟩, ⟨(-8, -12, -4), (0, 0, -1), 8, 6⟩, ⟨(-4, 0, 0), (-1, 1, -1), 14, 4⟩)
  | _ => (⟨(2, -2, 6), (0, 1, 1), 12, 5⟩, ⟨(4, 0, 0), (1, 1, 0), 14, 4⟩, ⟨(-2, 2, -2), (0, 3, 1), 26, 4⟩)

private def model8 (n : ℕ) : Model :=
  match n%8 with
  | 0 => (⟨(-2, 2, 2), (0, 1, 1), 12, 5⟩, ⟨(2, -2, 2), (2, 1, 1), 26, 4⟩, ⟨(0, 4, -4), (1, 1, 0), 14, 4⟩)
  | 1 => (⟨(4, 8, -8), (-1, 1, 0), 8, 6⟩, ⟨(-4, -4, -4), (-2, 1, 0), 14, 5⟩, ⟨(0, 0, 4), (-4, 3, 1), 26, 4⟩)
  | 2 => (⟨(4, 8, 4), (-1, 1, 0), 8, 6⟩, ⟨(0, 0, -4), (-1, 1, -1), 14, 4⟩, ⟨(-4, -4, 0), (-2, 1, 0), 14, 5⟩)
  | 3 => (⟨(4, 4, 0), (-1, 2, 0), 14, 4⟩, ⟨(-8, -4, -8), (-1, 1, 0), 8, 6⟩, ⟨(0, 0, 4), (-2, 2, 1), 14, 5⟩)
  | 4 => (⟨(4, 4, 4), (-1, 2, 0), 14, 4⟩, ⟨(0, 0, -4), (-2, 3, -1), 26, 4⟩, ⟨(-8, -4, 4), (-1, 1, 0), 8, 6⟩)
  | 5 => (⟨(-4, 4, 4), (-1, 0, 0), 8, 6⟩, ⟨(0, 4, -4), (-1, 0, -1), 14, 5⟩, ⟨(0, -4, 0), (-2, -1, -1), 26, 4⟩)
  | 6 => (⟨(-4, 4, 4), (-1, 0, 0), 8, 6⟩, ⟨(0, 0, -4), (-2, -1, -1), 26, 4⟩, ⟨(0, -4, 4), (-1, -1, 0), 14, 5⟩)
  | _ => (⟨(-4, 4, -8), (-1, 0, 0), 8, 6⟩, ⟨(0, -4, 0), (-1, -1, 0), 14, 5⟩, ⟨(0, 0, 4), (-2, 0, 1), 14, 5⟩)

private def model9 (n : ℕ) : Model :=
  match n%8 with
  | 0 => (⟨(4, -8, 8), (-1, 0, 1), 8, 6⟩, ⟨(4, 4, 4), (-2, 1, 2), 14, 5⟩, ⟨(-4, 0, -4), (-4, 1, 3), 26, 4⟩)
  | 1 => (⟨(4, -8, 8), (-1, 0, 1), 8, 6⟩, ⟨(0, 4, 0), (-4, 1, 3), 26, 4⟩, ⟨(-4, -4, -4), (-2, 0, 1), 14, 5⟩)
  | 2 => (⟨(4, 4, 0), (-1, 2, 1), 14, 5⟩, ⟨(-4, 0, -4), (-2, 2, 1), 14, 5⟩, ⟨(0, -4, 8), (-1, 1, 1), 8, 6⟩)
  | 3 => (⟨(-8, -4, 0), (0, -1, 0), 8, 6⟩, ⟨(0, 0, -4), (1, -2, -1), 14, 5⟩, ⟨(4, 0, 4), (1, -2, 0), 14, 4⟩)
  | 4 => (⟨(4, -4, 12), (0, -1, 0), 8, 6⟩, ⟨(-4, 0, -4), (0, -3, -1), 26, 4⟩, ⟨(4, 0, 0), (1, -2, -1), 14, 5⟩)
  | 5 => (⟨(-8, -4, -12), (0, -1, 0), 8, 6⟩, ⟨(4, 0, 0), (1, -2, 0), 14, 4⟩, ⟨(0, 0, 4), (0, -3, 1), 26, 4⟩)
  | 6 => (⟨(4, -4, 12), (0, -1, 0), 8, 6⟩, ⟨(-4, 0, 0), (-1, -1, 0), 14, 5⟩, ⟨(0, 0, -4), (0, -3, -1), 26, 4⟩)
  | _ => (⟨(0, 4, -4), (2, 0, -1), 14, 5⟩, ⟨(4, 8, 8), (1, 0, 0), 8, 6⟩, ⟨(0, -4, 0), (4, -1, -1), 26, 4⟩)

private def model10 (n : ℕ) : Model :=
  match n%8 with
  | 0 => (⟨(0, 0, -4), (2, 0, -1), 14, 5⟩, ⟨(0, 4, 0), (1, 1, 0), 14, 4⟩, ⟨(4, -4, 8), (1, 0, 0), 8, 6⟩)
  | 1 => (⟨(2, -2, 0), (2, 0, -1), 14, 5⟩, ⟨(-2, 2, -4), (1, 1, -1), 14, 5⟩, ⟨(2, 2, 4), (1, 1, 0), 14, 4⟩)
  | 2 => (⟨(4, 0, 4), (2, 0, -1), 14, 5⟩, ⟨(-4, -4, -8), (1, 0, -1), 8, 6⟩, ⟨(0, 4, 0), (1, 1, -1), 14, 5⟩)
  | 3 => (⟨(4, 2, -2), (0, 1, -1), 12, 5⟩, ⟨(-4, -4, -4), (-1, 1, -1), 14, 4⟩, ⟨(0, 2, 2), (-2, 3, -1), 26, 4⟩)
  | 4 => (⟨(4, 6, 2), (0, 1, -1), 12, 5⟩, ⟨(0, -2, -2), (0, 1, -3), 26, 4⟩, ⟨(-4, 0, 0), (-1, 1, -1), 14, 4⟩)
  | 5 => (⟨(-4, -2, -6), (0, 1, -1), 12, 5⟩, ⟨(-4, 0, 0), (-1, 2, 0), 14, 4⟩, ⟨(4, 2, 2), (0, 3, -1), 26, 4⟩)
  | 6 => (⟨(4, 2, -2), (0, 1, -1), 12, 5⟩, ⟨(-4, -2, -2), (-2, 3, -1), 26, 4⟩, ⟨(4, 4, 4), (-1, 2, 0), 14, 4⟩)
  | _ => (⟨(2, 0, 0), (2, 1, -3), 26, 4⟩, ⟨(-8, -2, -6), (0, 1, -1), 12, 5⟩, ⟨(2, 2, 2), (0, 3, -1), 26, 4⟩)

private def model11 (n : ℕ) : Model :=
  match n%8 with
  | 0 => (⟨(-2, -1, -3), (2, 1, -3), 26, 4⟩, ⟨(-2, 1, -1), (0, 3, -1), 26, 4⟩, ⟨(8, 2, 6), (1, 1, -1), 14, 5⟩)
  | 1 => (⟨(2, 0, 0), (2, 1, -3), 26, 4⟩, ⟨(-2, -2, -2), (0, 1, -3), 26, 4⟩, ⟨(0, 6, 2), (0, 1, -1), 12, 5⟩)
  | 2 => (⟨(2, 3, 1), (2, 1, -3), 26, 4⟩, ⟨(0, -6, -2), (1, 0, -2), 14, 5⟩, ⟨(-2, 1, -1), (0, 1, -3), 26, 4⟩)
  | 3 => (⟨(4, 0, 4), (-1, 0, 2), 14, 4⟩, ⟨(0, 4, 0), (-2, 1, 2), 14, 5⟩, ⟨(-8, -8, -4), (-1, 0, 1), 8, 6⟩)
  | 4 => (⟨(-4, 0, 0), (-1, 0, 2), 14, 4⟩, ⟨(0, -4, 0), (0, -1, 3), 26, 4⟩, ⟨(8, 12, 4), (0, 0, 1), 8, 6⟩)
  | 5 => (⟨(0, 0, 4), (-1, -1, 1), 14, 4⟩, ⟨(-4, 0, -4), (-1, -1, 0), 14, 5⟩, ⟨(4, -4, 0), (0, -1, 0), 8, 6⟩)
  | 6 => (⟨(2, -2, 4), (-1, -1, 1), 14, 4⟩, ⟨(-2, 2, 0), (-2, 0, 1), 14, 5⟩, ⟨(-2, -2, -4), (-1, -1, 0), 14, 5⟩)
  | _ => (⟨(0, -4, 0), (-1, -1, 1), 14, 4⟩, ⟨(4, 4, 8), (-1, 0, 1), 8, 6⟩, ⟨(-4, 0, -4), (-2, 0, 1), 14, 5⟩)

private def model12 (n : ℕ) : Model :=
  match n%8 with
  | 0 => (⟨(-2, -2, -2), (-4, 1, 1), 26, 4⟩, ⟨(2, 0, 8), (-2, 1, 1), 12, 5⟩, ⟨(0, 2, -2), (-4, 3, 1), 26, 4⟩)
  | 1 => (⟨(-1, -2, 2), (-4, 1, 1), 26, 4⟩, ⟨(1, 2, 2), (-4, 3, 1), 26, 4⟩, ⟨(-2, 0, -8), (-2, 1, 0), 14, 5⟩)
  | 2 => (⟨(0, 0, 4), (-4, 1, 1), 26, 4⟩, ⟨(0, 4, -4), (-2, 1, 0), 14, 5⟩, ⟨(-4, -8, -8), (-1, 0, 0), 8, 6⟩)
  | 3 => (⟨(-1, 2, -2), (-4, 1, 1), 26, 4⟩, ⟨(-2, -8, 0), (-2, 0, 1), 14, 5⟩, ⟨(1, 2, 2), (-4, 1, 3), 26, 4⟩)
  | 4 => (⟨(-2, -2, -2), (-4, 1, 1), 26, 4⟩, ⟨(0, -2, 2), (-4, 1, 3), 26, 4⟩, ⟨(2, 8, 0), (-2, 1, 1), 12, 5⟩)
  | 5 => (⟨(0, 4, 0), (-4, 1, 1), 26, 4⟩, ⟨(-4, -8, -8), (-1, 0, 0), 8, 6⟩, ⟨(0, -4, 4), (-2, 0, 1), 14, 5⟩)
  | 6 => (⟨(0, 2, -2), (4, -1, -3), 26, 4⟩, ⟨(2, 2, 2), (4, -1, -1), 26, 4⟩, ⟨(-2, -8, 0), (2, -1, -1), 12, 5⟩)
  | _ => (⟨(-1, -2, -2), (4, -1, -3), 26, 4⟩, ⟨(2, 8, 0), (2, 0, -1), 14, 5⟩, ⟨(1, -2, 2), (4, -1, -1), 26, 4⟩)

private def model13 (n : ℕ) : Model :=
  match n%8 with
  | 0 => (⟨(0, -4, 0), (4, -1, -3), 26, 4⟩, ⟨(-4, 8, -8), (1, 0, -1), 8, 6⟩, ⟨(4, 4, 4), (2, 0, -1), 14, 5⟩)
  | 1 => (⟨(0, 2, -2), (4, -1, -3), 26, 4⟩, ⟨(6, 0, 8), (2, -1, -1), 12, 5⟩, ⟨(-2, -2, -2), (4, -3, -3), 26, 4⟩)
  | 2 => (⟨(3, 2, 2), (4, -1, -3), 26, 4⟩, ⟨(1, -2, 2), (4, -3, -3), 26, 4⟩, ⟨(-6, 0, -8), (2, -1, -2), 14, 5⟩)
  | 3 => (⟨(4, 0, 4), (4, -1, -3), 26, 4⟩, ⟨(-4, -4, -4), (2, -1, -2), 14, 5⟩, ⟨(-4, 8, -8), (1, 0, -1), 8, 6⟩)
  | 4 => (⟨(4, 0, 4), (-2, -1, 3), 26, 4⟩, ⟨(-8, 4, -4), (-1, 0, 1), 8, 6⟩, ⟨(-4, -4, -4), (-1, -1, 1), 14, 4⟩)
  | 5 => (⟨(0, 4, 0), (-1, 1, 2), 14, 5⟩, ⟨(-4, -4, 0), (-1, 0, 2), 14, 4⟩, ⟨(8, 0, 4), (0, 0, 1), 8, 6⟩)
  | 6 => (⟨(4, 4, 2), (-1, 1, 2), 14, 5⟩, ⟨(-4, 0, -2), (-2, 1, 2), 14, 5⟩, ⟨(0, -4, 2), (-1, 0, 2), 14, 4⟩)
  | _ => (⟨(4, 0, 4), (-1, 1, 2), 14, 5⟩, ⟨(0, 8, -4), (-1, 1, 1), 8, 6⟩, ⟨(-4, -4, 0), (-2, 1, 2), 14, 5⟩)

private def model14 (n : ℕ) : Model :=
  match n%8 with
  | 0 => (⟨(-4, -2, 2), (0, -1, 1), 12, 5⟩, ⟨(0, -2, -2), (2, -3, 1), 26, 4⟩, ⟨(4, 4, 4), (1, -1, 1), 14, 4⟩)
  | 1 => (⟨(-4, -6, -2), (0, -1, 1), 12, 5⟩, ⟨(4, 0, 0), (1, -1, 1), 14, 4⟩, ⟨(0, 2, 2), (0, -1, 3), 26, 4⟩)
  | 2 => (⟨(-4, -6, -2), (0, -1, 1), 12, 5⟩, ⟨(4, 2, 2), (0, -1, 3), 26, 4⟩, ⟨(-4, 0, 0), (-1, 0, 2), 14, 4⟩)
  | 3 => (⟨(4, -2, 2), (0, -1, 1), 12, 5⟩, ⟨(4, 4, 4), (-1, 0, 2), 14, 4⟩, ⟨(-4, -2, -2), (-2, -1, 3), 26, 4⟩)
  | 4 => (⟨(4, 2, 6), (0, -1, 1), 12, 5⟩, ⟨(-4, -2, -2), (0, -3, 1), 26, 4⟩, ⟨(4, 0, 0), (1, -2, 0), 14, 4⟩)
  | 5 => (⟨(-4, -2, 2), (0, -1, 1), 12, 5⟩, ⟨(-4, -4, -4), (1, -2, 0), 14, 4⟩, ⟨(4, 2, 2), (2, -3, 1), 26, 4⟩)
  | 6 => (⟨(4, -2, 2), (0, -1, 1), 12, 5⟩, ⟨(0, 2, 2), (-2, -1, 3), 26, 4⟩, ⟨(-4, -4, -4), (-1, -1, 1), 14, 4⟩)
  | _ => (⟨(4, 2, 6), (0, -1, 1), 12, 5⟩, ⟨(-4, 0, 0), (-1, -1, 1), 14, 4⟩, ⟨(0, -2, -2), (0, -3, 1), 26, 4⟩)

private def model15 (n : ℕ) : Model :=
  match n%8 with
  | 0 => (⟨(4, 4, 0), (-2, 3, 3), 26, 4⟩, ⟨(-12, -4, -4), (-1, 1, 1), 8, 6⟩, ⟨(0, -4, 4), (-1, 1, 2), 14, 5⟩)
  | 1 => (⟨(-2, 0, 0), (-2, 3, 3), 26, 4⟩, ⟨(6, -2, 6), (0, 1, 1), 12, 5⟩, ⟨(0, 2, -2), (0, 3, 1), 26, 4⟩)
  | 2 => (⟨(1, -1, 3), (-2, 3, 3), 26, 4⟩, ⟨(3, 1, 1), (0, 3, 1), 26, 4⟩, ⟨(-6, 2, -6), (-1, 2, 1), 14, 5⟩)
  | 3 => (⟨(4, 0, 4), (-2, 3, 3), 26, 4⟩, ⟨(0, 4, -4), (-1, 2, 1), 14, 5⟩, ⟨(-12, -4, -4), (-1, 1, 1), 8, 6⟩)
  | 4 => (⟨(3, 1, 1), (0, 1, 3), 26, 4⟩, ⟨(1, 3, -1), (-2, 3, 3), 26, 4⟩, ⟨(-6, -6, 2), (-1, 1, 2), 14, 5⟩)
  | 5 => (⟨(0, -2, 2), (0, 1, 3), 26, 4⟩, ⟨(6, 6, -2), (0, 1, 1), 12, 5⟩, ⟨(-2, 0, 0), (-2, 3, 3), 26, 4⟩)
  | 6 => (⟨(-1, 1, 1), (0, 1, 3), 26, 4⟩, ⟨(2, -6, 2), (1, 0, 1), 14, 5⟩, ⟨(1, 3, -1), (2, 1, 1), 26, 4⟩)
  | _ => (⟨(0, -2, 2), (0, 1, 3), 26, 4⟩, ⟨(2, 0, 0), (2, 1, 1), 26, 4⟩, ⟨(-2, 6, -2), (0, 1, 1), 12, 5⟩)

def model (n : ℕ) : Model :=
  match n/8 with
  | 0 => model0 n
  | 1 => model1 n
  | 2 => model2 n
  | 3 => model3 n
  | 4 => model4 n
  | 5 => model5 n
  | 6 => model6 n
  | 7 => model7 n
  | 8 => model8 n
  | 9 => model9 n
  | 10 => model10 n
  | 11 => model11 n
  | 12 => model12 n
  | 13 => model13 n
  | 14 => model14 n
  | _ => model15 n


def step (a : Axis) (p : Vec) : Vec × ℕ × Bool :=
  let n := dot a.normal p
  let s := shiftCount n
  (shiftVector a.ray s, s*a.len, decide (n ≤ 4*(a.bound : ℤ)))

def localFold (p : Vec) : Vec × ℕ × Bool :=
  let (a,b,c) := model (locate p).val
  let (u,i,f) := step a p
  let (v,j,g) := step b p
  let (w,k,h) := step c p
  (p-u-v-w,i+j+k,f && g && h)

def row (p : Vec) : ℕ × ℕ :=
  let (b,c,_) := localFold p
  let code := anchorCode b
  (c+(code >>> 9), offsets (code%512))

def val (s : ℕ) (r : ℕ × ℕ) := r.1 + (r.2 >>> (4*s)) % 16

def star (p : Vec) := #[row p, row (p+(-1, 0, 0)), row (p+(-1, 0, 1)), row (p+(-1, 1, 0)), row (p+(-1, 1, 1)), row (p+(0, -1, 0)), row (p+(0, 0, -1)), row (p+(0, 0, 1)), row (p+(0, 1, 0)), row (p+(1, -1, -1)), row (p+(1, -1, 0)), row (p+(1, 0, -1)), row (p+(1, 0, 0))]
def check (p : Vec) : Bool :=
  let b := star p
  let a := b[0]!
  (val 0 a == 1 + min (min (val 1 a) (val 2 a)) (min (val 3 a) (val 4 a))) &&
  (val 1 a == 1 + min (min (val 0 a) (val 2 a)) (min (val 5 a) (val 6 a))) &&
  (val 2 a == 1 + min (min (val 0 a) (val 1 a)) (min (val 7 a) (val 8 a))) &&
  (val 3 a == 1 + min (min (val 0 a) (val 9 a)) (min (val 10 a) (val 11 a))) &&
  (if p=0 then val 4 a == 0 else (val 4 a == 1 + min (min (val 0 a) (val 6 a)) (min (val 8 a) (val 12 a)))) &&
  (val 5 a == 1 + min (min (val 1 a) (val 13 a)) (min (val 14 a) (val 15 a))) &&
  (val 6 a == 1 + min (min (val 1 a) (val 4 a)) (min (val 8 a) (val 16 a))) &&
  (val 7 a == 1 + min (min (val 2 a) (val 17 a)) (min (val 18 a) (val 19 a))) &&
  (val 8 a == 1 + min (min (val 2 a) (val 4 a)) (min (val 6 a) (val 20 a))) &&
  (val 9 a == 1 + min (min (val 3 a) (val 10 a)) (min (val 21 a) (val 22 a))) &&
  (val 10 a == 1 + min (min (val 3 a) (val 9 a)) (min (val 23 a) (val 24 a))) &&
  (val 11 a == 1 + min (min (val 3 a) (val 22 a)) (min (val 24 a) (val 25 a))) &&
  (val 12 a == 1 + min (min (val 4 a) (val 26 a)) (min (val 27 a) (val 28 a))) &&
  (val 13 a == 1 + min (min (val 5 a) (val 29 a)) (min (val 30 a) (val 31 a))) &&
  (val 14 a == 1 + min (min (val 5 a) (val 15 a)) (min (val 29 a) (val 32 a))) &&
  (val 15 a == 1 + min (min (val 5 a) (val 14 a)) (min (val 30 a) (val 33 a))) &&
  (val 16 a == 1 + min (min (val 6 a) (val 34 a)) (min (val 35 a) (val 36 a))) &&
  (val 17 a == 1 + min (min (val 7 a) (val 18 a)) (min (val 37 a) (val 38 a))) &&
  (val 18 a == 1 + min (min (val 7 a) (val 17 a)) (min (val 39 a) (val 40 a))) &&
  (val 19 a == 1 + min (min (val 7 a) (val 38 a)) (min (val 40 a) (val 41 a))) &&
  (val 20 a == 1 + min (min (val 8 a) (val 42 a)) (min (val 43 a) (val 44 a))) &&
  (val 21 a == 1 + min (min (val 9 a) (val 32 a)) (min (val 43 (b[12]!)) (val 44 (b[12]!)))) &&
  (val 22 a == 1 + min (min (val 9 a) (val 11 a)) (min (val 24 a) (val 38 (b[8]!)))) &&
  (val 23 a == 1 + min (min (val 10 a) (val 34 (b[7]!))) (min (val 35 (b[7]!)) (val 39 a))) &&
  (val 24 a == 1 + min (min (val 10 a) (val 11 a)) (min (val 22 a) (val 30 (b[4]!)))) &&
  (val 25 a == 1 + min (min (val 11 a) (val 31 (b[4]!))) (min (val 41 (b[8]!)) (val 45 a))) &&
  (val 26 a == 1 + min (min (val 12 a) (val 27 a)) (min (val 33 (b[3]!)) (val 35 a))) &&
  (val 27 a == 1 + min (min (val 12 a) (val 26 a)) (min (val 37 (b[3]!)) (val 43 a))) &&
  (val 28 a == 1 + min (min (val 12 a) (val 33 (b[3]!))) (min (val 37 (b[3]!)) (val 45 a))) &&
  (val 29 a == 1 + min (min (val 13 a) (val 14 a)) (min (val 30 a) (val 40 (b[11]!)))) &&
  (val 30 a == 1 + min (min (val 13 a) (val 15 a)) (min (val 24 (b[9]!)) (val 29 a))) &&
  (val 31 a == 1 + min (min (val 13 a) (val 25 (b[9]!))) (min (val 41 (b[11]!)) (val 46 a))) &&
  (val 32 a == 1 + min (min (val 14 a) (val 21 a)) (min (val 42 (b[12]!)) (val 44 (b[12]!)))) &&
  (val 33 a == 1 + min (min (val 15 a) (val 26 (b[10]!))) (min (val 28 (b[10]!)) (val 37 a))) &&
  (val 34 a == 1 + min (min (val 16 a) (val 23 (b[6]!))) (min (val 39 (b[6]!)) (val 46 a))) &&
  (val 35 a == 1 + min (min (val 16 a) (val 23 (b[6]!))) (min (val 26 a) (val 36 a))) &&
  (val 36 a == 1 + min (min (val 16 a) (val 35 a)) (min (val 39 (b[6]!)) (val 42 a))) &&
  (val 37 a == 1 + min (min (val 17 a) (val 27 (b[10]!))) (min (val 28 (b[10]!)) (val 33 a))) &&
  (val 38 a == 1 + min (min (val 17 a) (val 19 a)) (min (val 22 (b[5]!)) (val 40 a))) &&
  (val 39 a == 1 + min (min (val 18 a) (val 23 a)) (min (val 34 (b[7]!)) (val 36 (b[7]!)))) &&
  (val 40 a == 1 + min (min (val 18 a) (val 19 a)) (min (val 29 (b[2]!)) (val 38 a))) &&
  (val 41 a == 1 + min (min (val 19 a) (val 25 (b[5]!))) (min (val 31 (b[2]!)) (val 47 a))) &&
  (val 42 a == 1 + min (min (val 20 a) (val 32 (b[1]!))) (min (val 36 a) (val 43 a))) &&
  (val 43 a == 1 + min (min (val 20 a) (val 21 (b[1]!))) (min (val 27 a) (val 42 a))) &&
  (val 44 a == 1 + min (min (val 20 a) (val 21 (b[1]!))) (min (val 32 (b[1]!)) (val 47 a))) &&
  (val 45 a == 1 + min (min (val 25 a) (val 28 a)) (min (val 46 (b[4]!)) (val 47 (b[8]!)))) &&
  (val 46 a == 1 + min (min (val 31 a) (val 34 a)) (min (val 45 (b[9]!)) (val 47 (b[11]!)))) &&
  (val 47 a == 1 + min (min (val 41 a) (val 44 a)) (min (val 45 (b[5]!)) (val 46 (b[2]!))))

end OpenMath.A299896.Quick

/-! The unrolled 48-label checker evaluates a single cached row for each of
the 13 edge displacements. Its Boolean result equals the ordinary move-table
checker for every cell. -/

namespace OpenMath.A299896.Quick

open BarData BarTable

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private def shifted (p e : Vec) : Vec := if e = 0 then p else p + e

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem shifted_eq (p e : Vec) : shifted p e = p + e := by
  by_cases h : e = 0 <;> simp [shifted, h]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private def quickAt (p : Vec) (s : Fin 48) : Bool :=
  let v := val s.val (row p)
  let (a,b,c,d) := moves[s.val]!
  let cost := fun e : Neighbor => val e.1.val (row (shifted p e.2))
  let ordinary := v == 1 + min (min (cost a) (cost b)) (min (cost c) (cost d))
  if s = 4 then (if p = 0 then v == 0 else ordinary) else ordinary

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem quickAt_eq (hval : ∀ p (s : Fin 48), val s.val (row p) = distance p s)
    (p : Vec) (s : Fin 48) : quickAt p s = localOK p s := by
  generalize he : moves[s.val]! = quad
  obtain ⟨a,b,c,d⟩ := quad
  by_cases hs : s = 4 <;> by_cases hp : p = 0 <;>
    simp only [quickAt, localOK, he, hs, hp, and_true, and_false,
      if_true, if_false, shifted_eq, hval]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem all_labels : List.finRange 48 = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47] := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem fold_checks {α : Type*} (f : α → Bool) (l : List α) (start : Bool) :
    l.foldl (fun b x => b && f x) start = (start && l.all f) := by
  induction l generalizing start with
  | nil => simp
  | cons a l ih => simp [ih, Bool.and_assoc]

/- The move-table circuit specializes definitionally to the unrolled circuit
after expanding the fixed 48-entry label list. -/
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem check_eq_all (p : Vec) : check p = (List.finRange 48).all (quickAt p) := by
  rw [← Bool.true_and ((List.finRange 48).all (quickAt p)), ← fold_checks, all_labels]
  rfl

/- It suffices to prove that a cached row returns the certified distance for
each label. Then the explicit array code implements exactly `cellOK`. -/
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem check_eq_cellOK (hval : ∀ p (s : Fin 48), val s.val (row p) = distance p s)
    (p : Vec) : check p = cellOK p := by
  rw [check_eq_all]
  unfold cellOK
  congr 1
  funext s
  exact quickAt_eq hval p s

end OpenMath.A299896.Quick

/-! The accelerated row lookup preserves the mathematical candidate at every
integer point and every graph label. The finite tests here concern only the
two representations of the chart normals, ray data and packed offset rows. -/

namespace OpenMath.A299896.Quick

open BarData


set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def canonicalAxis (c : Fin 128) (j : Fin 3) : Axis :=
  let i := activeRay c j
  ⟨row4 c j, ray i, length i, 3 + variation i⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem model_eq :
    ∀ c : Fin 128, model c.val = (canonicalAxis c 0, canonicalAxis c 1, canonicalAxis c 2) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem offset_eq : ∀ i : Fin 512,
    FastBarTable.offsets i = BarTable.offsets[i.val]?.getD 0 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem localFold_eq_foldIn (p : Vec) :
    localFold p = foldIn (FastChart.locate p) p := by
  unfold localFold
  rw [model_eq]
  change _ = foldIn (locate p) p
  simp only [step, canonicalAxis, foldIn, Nat.cast_add, Nat.cast_ofNat]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem row_value {F : RationalFan (Fin 66) (Fin 128) Vec} (M : ChartModel F)
    (p : Vec) (s : Fin 48) : val s.val (row p) = BarTable.distance p s := by
  unfold row
  rw [localFold_eq_foldIn, ← M.fold_eq_foldIn (FastChart.locates p)]
  generalize hh : fold p = f
  rw [BarTable.distance, hh]
  rcases f with ⟨b,c,t⟩
  change c + (FastBarTable.anchorCode b >>> 9) +
      ((FastBarTable.offsets (FastBarTable.anchorCode b % 512) >>> (4*s.val)) % 16) =
    c + ((FastBarTable.anchorCode b >>> 9) +
      ((BarTable.offsets[FastBarTable.anchorCode b % 512]?.getD 0 >>> (4*s.val)) % 16))
  rw [offset_eq ⟨_, Nat.mod_lt _ (by decide)⟩, Nat.add_assoc]

end OpenMath.A299896.Quick

/-! The entire geometric and graph-distance argument, including the equivalence
of the packing optimizations, reduces to the 128 explicitly bounded cone tests. -/

namespace OpenMath.A299896

open OMA.S_oeis_a299896

/- A successful finite scan certifies the actual distance from the official
root to every vertex of the infinite bar net. -/
theorem metric_of_scan
    (scan : ∀ c, CoreScan.checkCone Quick.check c = true) (x : Vertex) :
    bar.edist origin x = BarTable.distance x.2 x.1 := by
  apply BarTable.edist_eq_distance
  intro p hp
  rw [← Quick.check_eq_cellOK (Quick.row_value BarData.model)]
  exact CoreScan.core_checked_of_cones BarData.model Quick.check scan p hp

/- With a clipping threshold of two, a coordinate strictly above two already
has an available integer ray translation. The smaller scan has 14,338 cells. -/
theorem metric_of_tight_scan
    (scan : ∀ c, CoreScan.checkConeAt 2 Quick.check c = true) (x : Vertex) :
    bar.edist origin x = BarTable.distance x.2 x.1 := by
  apply BarTable.edist_eq_distance_of_coreAt BarData.fan BarData.model 2 (by decide)
    BarTable.edge_coordinate_drop _ x
  intro p hp
  rw [← Quick.check_eq_cellOK (Quick.row_value BarData.model)]
  exact CoreScan.core_checked_of_conesAt BarData.model 2 Quick.check scan p hp

end OpenMath.A299896

/-! Closed finite certificates for the 128 cones of the sharpened distance
check. A checked index is data, so Lean elaborates these records in sequence.
Each proof tests all admissible lattice residues and the 48 graph labels. -/


theorem conditional_solution
 (hl : ∀ c : Fin 128, OpenMath.A299896.BarHistogram.ledger c = OpenMath.A299896.BarHistogram.ledgerRows[c.val]!)
 (hc : ∀ c : Fin 128, OpenMath.A299896.CoreScan.checkConeAt 2 OpenMath.A299896.Quick.check c = true) :
 type_of% @OMA.S_oeis_a299896.main :=
 OpenMath.A299896.BarHistogram.root_of_ledger OpenMath.A299896.BarData.model hl
   (OpenMath.A299896.metric_of_tight_scan hc)
#print axioms conditional_solution
