import OMAStatements.S_oeis_a299896
import Mathlib
-- Source: https://github.com/Vioano/open-math-agents/blob/ed8fd5c638ca11686a8a6fd194eb06e3da72e667/proofs/oeis-a299896.lean
-- Finite scans are factored through checked packed point lists.
namespace OpenMath.A299896.ChartCount
def weight (ds:List ℕ) (k:Fin ds.length → ℕ):ℕ:=
  ∑ i,ds.get i*k i
noncomputable def shell (ds:List ℕ) (base n:ℕ):ℕ:=
  Nat.card {k:Fin ds.length → ℕ // base+weight ds k=n}
theorem finiteShell (ds:List ℕ) (base n:ℕ) (hpos:∀ d ∈ ds,0 < d) :
    Finite {k:Fin ds.length → ℕ // base+weight ds k=n}:=by
  let f:{k:Fin ds.length → ℕ // base+weight ds k=n} → (Fin ds.length → Fin (n+1)):=
    fun k i=>⟨k.val i,by
      have hle:=Nat.le_mul_of_pos_left (k.val i) (hpos _ (ds.get_mem i))
      have hweight:ds.get i*k.val i ≤ weight ds k.val:=
        Finset.single_le_sum (f:=fun j=>ds.get j*k.val j)
          (fun _ _=>Nat.zero_le _) (Finset.mem_univ i)
      have hk:=k.property
      omega⟩
  apply Finite.of_injective f
  intro x y eq
  apply Subtype.ext
  funext i
  exact congrArg (fun q:Fin (n+1)=>q.val) (congrFun eq i)
variable {A V:Type*} (ds:A → List ℕ) (base:A → ℕ)
private def sigmaFiber {α:Type*} (B:α → Type*) (P:∀ a,B a → Prop) :
    {y:Σ a,B a // P y.1 y.2} ≃ Σ a,{b:B a // P a b} where
  toFun y:=⟨y.val.1,⟨y.val.2,y.property⟩⟩
  invFun y:=⟨⟨y.1,y.2.val⟩,y.2.property⟩
  left_inv _:=rfl
  right_inv _:=rfl
def sphereEquiv (e:V ≃ Σ a,(Fin (ds a).length → ℕ)) (distance:V → ℕ)
    (h:∀ x,distance x=base (e x).1+weight (ds (e x).1) (e x).2) (n:ℕ) :
    {x:V // distance x=n} ≃
      Σ a,{k:Fin (ds a).length → ℕ // base a+weight (ds a) k=n}:=
  (e.subtypeEquiv (q:=fun y=>base y.1+weight (ds y.1) y.2=n)
    (fun x=>by rw [h x])).trans
    (sigmaFiber (fun a=>Fin (ds a).length → ℕ) (fun a k=>base a+weight (ds a) k=n))
theorem ncard_sphere [Fintype A] (e:V ≃ Σ a,(Fin (ds a).length → ℕ))
    (distance:V → ℕ) (hpos:∀ a d,d ∈ ds a → 0 < d)
    (h:∀ x,distance x=base (e x).1+weight (ds (e x).1) (e x).2) (n:ℕ) :
    {x:V | distance x=n}.ncard=∑ a,shell (ds a) (base a) n:=by
  let _:∀ a,Finite {k:Fin (ds a).length → ℕ // base a+weight (ds a) k=n}:=
    fun a=>finiteShell _ _ _ (hpos a)
  change Nat.card {x:V // distance x=n}=_
  exact (Nat.card_congr (sphereEquiv ds base e distance h n)).trans Nat.card_sigma
theorem ncard_edist [Fintype A] (G:SimpleGraph V) (root:V)
    (e:V ≃ Σ a,(Fin (ds a).length → ℕ))
    (hpos:∀ a d,d ∈ ds a → 0 < d)
    (h:∀ x,G.edist root x=↑(base (e x).1+weight (ds (e x).1) (e x).2)) (n:ℕ) :
    {x:V | G.edist root x=↑n}.ncard=∑ a,shell (ds a) (base a) n:=by
  convert ncard_sphere ds base e (fun x=>base (e x).1+weight (ds (e x).1) (e x).2)
    hpos (fun _=>rfl) n using 1
  congr 1
  ext x
  change G.edist root x=↑n ↔ _
  rw [h]
  exact ENat.natCast_inj
theorem sum_by_class {B:Type*} [Fintype A] [Fintype B] [DecidableEq B]
    (label:A → B) (f:B → ℕ) :
    ∑ a,f (label a) =
      ∑ b,(Finset.univ.filter (fun a=>label a=b)).card*f b:=by
  rw [← Finset.sum_fiberwise Finset.univ label (fun a=>f (label a))]
  apply Finset.sum_congr rfl
  intro b _
  calc
    _=∑ _a ∈ Finset.univ.filter (fun a=>label a=b),f b:=by
      apply Finset.sum_congr rfl
      intro a ha
      rw [(Finset.mem_filter.mp ha).2]
    _=_:=by simp
end OpenMath.A299896.ChartCount
namespace OpenMath.A299896.GeneratingFunction
open scoped PowerSeries
abbrev Series:=PowerSeries ℤ
noncomputable def poly:List ℤ → Series
  | []=>0
  | a :: t=>PowerSeries.C a+PowerSeries.X*poly t
theorem coeff_poly (p:List ℤ) (n:ℕ) :
    PowerSeries.coeff n (poly p)=p.getD n 0:=by
  induction p generalizing n with
  | nil=>simp [poly,List.getD]
  | cons a t ih=>
    cases n with
    | zero=>simp [poly,List.getD]
    | succ n=>
      rw [show poly (a :: t)=PowerSeries.C a+PowerSeries.X*poly t by rfl,map_add,
        PowerSeries.coeff_C,PowerSeries.coeff_succ_X_mul,ih]
      simp [List.getD]
def add:List ℤ → List ℤ → List ℤ
  | [],b=>b
  | a,[]=>a
  | a :: p,b :: q=>(a+b) :: add p q
theorem poly_add (p q:List ℤ):poly (add p q)=poly p+poly q:=by
  induction p generalizing q with
  | nil=>simp [add,poly]
  | cons a p ih=>
    cases q with
    | nil=>simp [add,poly]
    | cons b q=>simp only [add,poly,map_add,ih]; ring
theorem poly_scale (c:ℤ) (p:List ℤ) :
    poly (p.map (c*·))=PowerSeries.C c*poly p:=by
  induction p with
  | nil=>simp [poly]
  | cons a p ih=>simp only [List.map_cons,poly,map_mul,ih]; ring
def mul:List ℤ → List ℤ → List ℤ
  | [],_=>[]
  | a :: p,q=>add (q.map (a*·)) (0 :: mul p q)
theorem poly_mul (p q:List ℤ):poly (mul p q)=poly p*poly q:=by
  induction p with
  | nil=>simp [mul,poly]
  | cons a p ih=>simp only [mul,poly_add,poly_scale,poly,map_zero,zero_add,ih]; ring
theorem poly_shift (d:ℕ) (p:List ℤ) :
    poly (List.replicate d 0 ++ p)=PowerSeries.X ^ d*poly p:=by
  induction d with
  | zero=>simp
  | succ d ih=>simp [List.replicate_succ,poly,ih,pow_succ']; ring
def difference (d:ℕ) (p:List ℤ):=
  add p (List.replicate d 0 ++ p.map ((-1:ℤ)*·))
theorem poly_difference (d:ℕ) (p:List ℤ) :
    poly (difference d p)=(1-PowerSeries.X^d)*poly p:=by
  simp only [difference,poly_add,poly_shift,poly_scale,map_neg,map_one]; ring
def applyFactors (ds:List ℕ) (p:List ℤ):=ds.foldr difference p
noncomputable def factors (ds:List ℕ):Series:=
  (ds.map fun d=>1 - PowerSeries.X^d).prod
theorem poly_factors (ds:List ℕ) (p:List ℤ) :
    poly (applyFactors ds p)=factors ds*poly p:=by
  induction ds with
  | nil=>simp [applyFactors,factors]
  | cons d ds ih=>
    change poly (difference d (applyFactors ds p))=_ 
    rw [poly_difference,ih]; simp [factors,mul_assoc]
def trim:List ℤ → List ℤ
  | []=>[]
  | a :: t=>let u:=trim t; if a=0 ∧ u=[] then [] else a :: u
theorem poly_trim (p:List ℤ):poly (trim p)=poly p:=by
  induction p with
  | nil=>rfl
  | cons a t ih=>
    simp only [trim]
    split
    · rename_i h
      rw [h.2] at ih; simp [poly,← ih,h.1]
    · simp [poly,ih]
theorem coefficients_of_series (p q:List ℤ) (a:ℕ → ℤ)
    (h:poly q*PowerSeries.mk a=poly p) (n:ℕ) :
    (∑ j ∈ Finset.range (n+1),q.getD j 0*a (n-j))=p.getD n 0:=by
  have h':=congrArg (PowerSeries.coeff (R:=ℤ) n) h
  rw [PowerSeries.coeff_mul] at h'
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j=>
    PowerSeries.coeff i (poly q)*PowerSeries.coeff j (PowerSeries.mk a)) n] at h'
  simpa only [coeff_poly,PowerSeries.coeff_mk] using h'
noncomputable def geometric (d:ℕ):Series:=
  PowerSeries.mk fun n=>if d ∣ n then 1 else 0
theorem geometric_identity (d:ℕ) (hd:0 < d) :
    (1 - PowerSeries.X^d)*geometric d=1:=by
  ext n
  rw [sub_mul,one_mul,map_sub,PowerSeries.coeff_X_pow_mul',PowerSeries.coeff_one]
  simp only [geometric,PowerSeries.coeff_mk]
  by_cases hn:n=0
  · subst n; simp [Nat.not_le_of_lt hd]
  · rw [if_neg hn]
    by_cases hdn:d ≤ n
    · obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le hdn
      simp
    · simp [hdn,Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hn) (Nat.lt_of_not_ge hdn)]
noncomputable def geometricProduct (ds:List ℕ):Series:=(ds.map geometric).prod
theorem cancel_geometric (ds:List ℕ) (h:∀ d ∈ ds,0 < d) :
    factors ds*geometricProduct ds=1:=by
  induction ds with
  | nil=>simp [factors,geometricProduct]
  | cons d t ih=>
    have h₁:=geometric_identity d (h d (by simp))
    have h₂:=ih (fun j hj=>h j (by simp [hj]))
    change ((1 - PowerSeries.X^d)*factors t)*(geometric d*geometricProduct t)=1
    rw [mul_mul_mul_comm,h₁,h₂,one_mul]
abbrev Group:=List ℕ × List ℤ
def allLengths:List ℕ:=[8,12,14,14,14,26,26]
def complement (ds:List ℕ):=allLengths.diff ds
def clearedGroup (g:Group):=applyFactors (complement g.1) g.2
def cleared:List Group → List ℤ
  | []=>[]
  | g :: t=>add (clearedGroup g) (cleared t)
noncomputable def contribution (g:Group):=poly g.2*geometricProduct g.1
noncomputable def series (gs:List Group):Series:=(gs.map contribution).sum
theorem clear_groups (gs:List Group) (hs:∀ g ∈ gs,
    (g.1 ++ complement g.1).Perm allLengths ∧ ∀ d ∈ g.1,0 < d) :
    factors allLengths*series gs=poly (cleared gs):=by
  induction gs with
  | nil=>simp [series,cleared,poly]
  | cons g t ih=>
    have hg:=hs g (by simp)
    have ht:=ih (fun z hz=>hs z (by simp [hz]))
    have he:factors g.1*factors (complement g.1)=factors allLengths:=by
      simpa [factors] using (hg.1.map (fun (d:ℕ)=>1 - (PowerSeries.X:Series)^d)).prod_eq
    change factors allLengths*(contribution g+series t)=poly (add (clearedGroup g) (cleared t))
    rw [mul_add,ht,poly_add,clearedGroup,poly_factors]
    congr 1
    rw [← he,contribution]
    calc
      _=(factors g.1*geometricProduct g.1)*(factors (complement g.1)*poly g.2):=by ring
      _=_:=by rw [cancel_geometric _ hg.2,one_mul]
def histogramGroups:List Group:=
 [
  ([],List.replicate 0 0 ++ [1,4,8,14,21,34,53,71,90,108,133,159,190,222,231,242,269,305,365,433,503,
     578,607,622,669,681,676,595,534,495,500,511,600,686,774,831,868,910,932,
     942,924,820,738,598,566,557,532,563,557,534,523,445,371,269,175,109,80,
     36,0,17,44,82,139,190,232,254,236,189,132,72,33,12]),
  ([8],List.replicate 11 0 ++ [2,8,26,55,75,80,90,81,75,64,20,0,0,0,16,72,158,248,340,356,348,298,234,
     178,56,0,10,38,86,168,257,312,365,342,277,216,135,76,22,0,22,94,180,
     254,346,372,368,310,196,122,40]),
  ([8,14],List.replicate 39 0 ++ [16,72,158,248,340,356,348,298,234,178,56,0,0,0,24,104,202,272,330,336,330,
     288,222,152,44,0,22,94,180,254,346,372,368,310,196,122,40]),
  ([8,14,14],List.replicate 67 0 ++ [12,52,101,136,165,168,165,144,111,76,22]),
  ([8,14,26],List.replicate 91 0 ++ [22,94,180,254,346,372,368,310,196,122,40]),
  ([8,26],List.replicate 63 0 ++ [10,38,74,116,156,176,200,174,112,72,24,0,0,0,22,94,180,254,346,372,368,
     310,196,122,40]),
  ([12],List.replicate 19 0 ++ [4,10,16,26,34,46,54,64,76,90,126,160,192,200,161,108,83,69,55,55,51,51,
     48,61,94,110,147,194,211,261,331,353,329,287,244,227,230,250,274,258,
     212,144,104,106,110,110,102,74,48,46,24,0,17,44,65,95,125,137,129,99,
     60,33,12]),
  ([12,14],List.replicate 47 0 ++ [7,12,19,41,55,55,51,51,48,61,94,110,110,102,74,48,46,24,0,0,0,0,0,0,0,
     0,14,24,38,82,110,110,102,74,48,46,24]),
  ([12,14,26],List.replicate 80 0 ++ [14,24,38,82,110,110,102,74,48,46,24,0,0,0,0,0,0,0,0,14,24,38,82,110,
     110,102,74,48,46,24]),
  ([12,26],List.replicate 52 0 ++ [20,48,72,118,160,192,200,154,96,64,28,0,0,0,14,24,38,82,110,164,238,276,
     356,456,490,458,420,392,390,432,500,548,516,410,264,170,130,110,110,102,
     74,48,46,24,0,34,88,130,190,250,274,258,198,120,66,24]),
  ([12,26,26],List.replicate 97 0 ++ [17,44,65,95,125,137,129,133,148,163,202,250,274,258,198,120,66,24,0,0,0,
     0,0,0,0,0,17,44,65,95,125,137,129,99,60,33,12]),
  ([14],List.replicate 23 0 ++ [4,22,48,82,146,171,170,189,235,277,347,401,505,530,532,564,553,505,419,413,
     459,504,516,624,630,642,663,645,678,723,768,809,698,629,470,416,349,322,
     356,393,403,404,320,234,140,76,49,47,24,0,0,0,17,44,65,95,125,137,129,
     99,60,33,12]),
  ([14,14],List.replicate 44 0 ++ [12,72,99,146,153,176,159,158,147,161,142,155,174,167,158,125,138,127,136,
     165,168,177,216,210,226,175,180,153,150,99,72,12]),
  ([14,14,14],List.replicate 58 0 ++ [4,24,33,50,51,60,51,50,33,24,4,0,0,0,0,0,0,0,0,0,0,4,24,33,50,51,60,
     51,50,33,24,4]),
  ([14,26],List.replicate 68 0 ++ [60,188,294,446,598,652,626,546,471,467,484,572,644,630,548,377,299,262,250,
     344,393,403,404,320,234,140,76,49,47,24,0,0,0,34,88,130,190,250,274,
     258,198,120,66,24]),
  ([14,26,26],List.replicate 94 0 ++ [34,88,130,190,250,274,258,215,164,131,119,125,137,129,99,60,33,12,0,0,0,
     0,0,0,0,0,0,0,0,0,0,0,0,17,44,65,95,125,137,129,99,60,33,12]),
  ([26],List.replicate 40 0 ++ [12,42,68,112,154,184,202,204,227,263,316,390,446,460,454,451,481,578,712,
     852,938,944,957,997,1022,1052,1068,1024,940,809,799,810,766,774,721,665,
     642,570,508,398,274,169,113,48,0,34,88,164,278,380,464,508,472,378,264,
     144,66,24]),
  ([26,26],List.replicate 73 0 ++ [17,44,65,95,125,137,129,133,148,163,202,250,291,302,280,259,256,256,254,
     270,277,262,262,283,286,258,215,164,131,119,125,137,129,99,60,33,12,0,
     17,44,82,139,190,232,254,236,189,132,72,33,12])]
def multiplier:List ℤ:=
  [1,1,-2,-3,0,3,3,1,-2,-5,-3,3,5,3,0,-5,-6,0,6,5,0,-3,-5,-3,3,5,1,-2,
     -1,0,0,0,-1,-2,1,5,3,-3,-5,-3,0,5,6,0,-6,-5,0,3,5,3,-3,-5,-2,1,
     3,3,0,-3,-2,1,1]
open OMA.S_oeis_a299896
private theorem lengths_valid:∀ g ∈ histogramGroups,
    (g.1 ++ complement g.1).Perm allLengths ∧ ∀ d ∈ g.1,0 < d:=by
  decide +kernel
private theorem check_denominator :
    trim (mul multiplier denominator)=trim (applyFactors allLengths [1]):=by
  decide +kernel
private theorem check_numerator :
    trim (cleared histogramGroups)=trim (mul multiplier numerator):=by
  decide +kernel
theorem histogram_identity:poly denominator*series histogramGroups=poly numerator:=by
  have hD:=congrArg poly check_denominator
  have hP:=congrArg poly check_numerator
  simp only [poly_trim,poly_mul,poly_factors] at hD hP
  have hOne:poly [1]=1:=by simp [poly]
  rw [hOne,mul_one] at hD
  have hH:poly multiplier ≠ 0:=by
    intro h
    have hc:=congrArg (PowerSeries.coeff (R:=ℤ) 0) h
    rw [coeff_poly] at hc
    norm_num [multiplier,List.getD] at hc
  apply mul_left_cancel₀ hH
  rw [← mul_assoc,hD,clear_groups _ lengths_valid,hP]
theorem shell_recurrence_of_histogram
    (h:PowerSeries.mk (fun n=>(coordination n:ℤ))=series histogramGroups) :
    ∀ n:ℕ,(∑ j ∈ Finset.range (n+1),denominator.getD j 0*(coordination (n-j):ℤ)) =
      numerator.getD n 0:=by
  apply coefficients_of_series numerator denominator (fun n=>(coordination n:ℤ))
  rw [h]
  exact histogram_identity
end OpenMath.A299896.GeneratingFunction
namespace OpenMath.A299896.GeneratingFunction
open ChartCount
open scoped PowerSeries
private noncomputable def admissible (ds:List ℕ) (n:ℕ) :
    Finset (Fin ds.length →₀ ℕ):=by
  classical
  exact (Finset.finsuppAntidiag Finset.univ n).filter (fun l=>∀ i,ds.get i ∣ l i)
private noncomputable def weightedEquiv (ds:List ℕ) (base n:ℕ) (hb:base ≤ n)
    (hds:∀ d ∈ ds,0 < d) :
    {k:Fin ds.length → ℕ // base+weight ds k=n} ≃ ↥(admissible ds (n-base)):=by
  classical
  refine
    { toFun:=fun k=>⟨Finsupp.equivFunOnFinite.symm (fun i=>ds.get i*k.val i),?_⟩
      invFun:=fun l=>⟨fun i=>l.val i / ds.get i,?_⟩
      left_inv:=fun k=>?_
      right_inv:=fun l=>?_ }
  · have hk:=k.property
    unfold weight at hk
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_finsuppAntidiag.mpr ⟨?_,Finset.subset_univ _⟩,?_⟩
    · change ∑ i,ds.get i*k.val i=n-base
      omega
    · intro i
      exact Nat.dvd_mul_right _ _
  · have hl:=Finset.mem_filter.mp (show l.val ∈
      (Finset.finsuppAntidiag Finset.univ (n-base)).filter (fun t=>∀ j,ds.get j ∣ t j) from
      l.property)
    have hsum:=(Finset.mem_finsuppAntidiag.mp hl.1).1
    change base+∑ i,ds.get i*(l.val i / ds.get i)=n
    simp_rw [Nat.mul_div_cancel' (hl.2 _)]
    rw [hsum]
    omega
  · apply Subtype.ext
    funext i
    exact Nat.mul_div_cancel_left _ (hds _ (List.get_mem ds i))
  · apply Subtype.ext
    ext i
    have hl:=(Finset.mem_filter.mp (show l.val ∈
      (Finset.finsuppAntidiag Finset.univ (n-base)).filter (fun t=>∀ j,ds.get j ∣ t j) from
      l.property)).2
    exact Nat.mul_div_cancel' (hl i)
theorem weighted_shell_coefficient (ds:List ℕ) (base n:ℕ)
    (hds:∀ d ∈ ds,0 < d) :
    (shell ds base n:ℤ)=PowerSeries.coeff n (PowerSeries.X^base*geometricProduct ds):=by
  classical
  rw [PowerSeries.coeff_X_pow_mul']
  by_cases hb:base ≤ n
  · rw [if_pos hb]
    have hprod:geometricProduct ds=∏ i:Fin ds.length,geometric (ds.get i):=by
      rw [geometricProduct,← Fin.prod_ofFn]
      congr 1
      exact (List.ofFn_getElem_eq_map ds geometric).symm
    rw [hprod,PowerSeries.coeff_prod]
    simp only [geometric,PowerSeries.coeff_mk,Fintype.prod_boole]
    calc
      _=((admissible ds (n-base)).card:ℤ):=by
        exact_mod_cast (Nat.card_congr (weightedEquiv ds base n hb hds)).trans
          (Nat.card_eq_fintype_card.trans (Fintype.card_coe _))
      _=_:=by
        convert! (Finset.sum_boole (R:=ℤ) (fun t:Fin ds.length →₀ ℕ=>∀ i,ds.get i ∣ t i)
          (Finset.finsuppAntidiag Finset.univ (n-base))).symm using 3
  · rw [if_neg hb]
    have:IsEmpty {k:Fin ds.length → ℕ // base+weight ds k=n}:=
      ⟨fun k=>hb (k.property ▸ Nat.le_add_right _ _)⟩
    simp [shell]
end OpenMath.A299896.GeneratingFunction
namespace OpenMath.A299896.ChartAssembly
open ChartCount GeneratingFunction
variable {A V:Type*} [Fintype A]
theorem base_polynomial (gs:List Group) (label:A → Fin gs.length) (base:A → ℕ)
    (h:∀ j d,(gs.get j).2.getD d 0 =
      ↑(Finset.univ.filter (fun a=>label a=j ∧ base a=d)).card) (j:Fin gs.length) :
    poly (gs.get j).2 =
      ∑ a ∈ Finset.univ.filter (fun a=>label a=j),(PowerSeries.X:Series) ^ base a:=by
  ext d
  rw [coeff_poly,h,map_sum]
  simp only [PowerSeries.coeff_X_pow,eq_comm (a:=d),Finset.sum_boole,Finset.filter_filter]
theorem sum_by_histogram (gs:List Group) (label:A → Fin gs.length) (base:A → ℕ)
    (h:∀ j d,(gs.get j).2.getD d 0 =
      ↑(Finset.univ.filter (fun a=>label a=j ∧ base a=d)).card) :
    (∑ a,(PowerSeries.X:Series) ^ base a*geometricProduct (gs.get (label a)).1) =
      series gs:=by
  have hlist:series gs=∑ j:Fin gs.length,contribution (gs.get j):=by
    change (gs.map contribution).sum=_
    conv_lhs=>rw [← List.ofFn_get gs,List.map_ofFn,List.sum_ofFn]
    rfl
  rw [hlist,← Finset.sum_fiberwise Finset.univ label
    (fun a=>(PowerSeries.X:Series) ^ base a*geometricProduct (gs.get (label a)).1)]
  apply Finset.sum_congr rfl
  intro j _
  rw [contribution,base_polynomial gs label base h j,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a ha
  rw [(Finset.mem_filter.mp ha).2]
theorem sphere_series_of_histogram (G:SimpleGraph V) (root:V)
    (gs:List Group) (label:A → Fin gs.length) (base:A → ℕ)
    (e:V ≃ Σ a,(Fin (gs.get (label a)).1.length → ℕ))
    (hpos:∀ a d,d ∈ (gs.get (label a)).1 → 0 < d)
    (hdist:∀ x,G.edist root x =
      ↑(base (e x).1+weight (gs.get (label (e x).1)).1 (e x).2))
    (hcount:∀ j d,(gs.get j).2.getD d 0 =
      ↑(Finset.univ.filter (fun a=>label a=j ∧ base a=d)).card) :
    PowerSeries.mk (fun n=>({x:V | G.edist root x=↑n}.ncard:ℤ))=series gs:=by
  rw [← sum_by_histogram gs label base hcount]
  ext n
  rw [PowerSeries.coeff_mk,ncard_edist _ base G root e hpos hdist,Nat.cast_sum,map_sum]
  exact Finset.sum_congr rfl fun a _=>weighted_shell_coefficient _ _ _ (hpos a)
open OMA.S_oeis_a299896
private theorem histogram_weights_positive (j:Fin histogramGroups.length)
    (d:ℕ) (hd:d ∈ (histogramGroups.get j).1):0 < d:=by
  have valid:∀ i:Fin histogramGroups.length,
      (histogramGroups.get i).1.all (fun w=>decide (0 < w))=true:=by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (valid j) d hd)
theorem recurrence_of_distance_charts (label:A → Fin histogramGroups.length) (base:A → ℕ)
    (e:Vertex ≃ Σ a,(Fin (histogramGroups.get (label a)).1.length → ℕ))
    (hdist:∀ v,bar.edist origin v =
      ↑(base (e v).1+weight (histogramGroups.get (label (e v).1)).1 (e v).2))
    (hcount:∀ j d,(histogramGroups.get j).2.getD d 0 =
      ↑(Finset.univ.filter (fun a=>label a=j ∧ base a=d)).card) :
    ∀ n:ℕ,(∑ j ∈ Finset.range (n+1),denominator.getD j 0*(coordination (n-j):ℤ)) =
      numerator.getD n 0:=by
  apply shell_recurrence_of_histogram
  exact sphere_series_of_histogram bar origin histogramGroups label base e
    (fun a=>histogram_weights_positive (label a)) hdist hcount
end OpenMath.A299896.ChartAssembly
namespace OpenMath.A299896
variable {I C P S:Type*} [Fintype I] [DecidableEq I] [AddCommGroup P]
structure ConeRows (I C P:Type*) [Fintype I] [DecidableEq I] [AddCommGroup P] where
  ray:I → P
  active:C → Finset I
  row:C → I → P →+ ℚ
  inactive:∀ c i,i ∉ active c → row c i=0
  dual:∀ c i,i ∈ active c → ∀ j,row c j (ray i)=if i=j then 1 else 0
  chart:P → C
  covers:∀ p i,0 ≤ row (chart p) i p
structure RationalFan (I C P:Type*) [Fintype I] [DecidableEq I] [AddCommGroup P]
    extends ConeRows I C P where
  agree:∀ c d p,(∀ i,0 ≤ row c i p) → (∀ i,0 ≤ row d i p) →
    ∀ i,row c i p=row d i p
namespace ConeRows
variable (F:ConeRows I C P)
def RowExpansion:Prop:=∀ c d i p,F.row d i p =
  ∑ j ∈ F.active c,F.row c j p*F.row d i (F.ray j)
abbrev Lattice3:=ℤ × ℤ × ℤ
def axis:Fin 3 → Lattice3:=![(1,0,0),(0,1,0),(0,0,1)]
private theorem lattice3_ext {f g:Lattice3 →+ ℚ}
    (h:∀ j,f (axis j)=g (axis j)) (p:Lattice3):f p=g p:=by
  obtain ⟨x,y,z⟩:=p
  have he:(x,y,z)=x • axis 0+y • axis 1+z • axis 2:=by
    ext <;> simp [axis]
  rw [he]
  simp only [map_add,map_zsmul,h]
theorem rowExpansion_of_axes (F:ConeRows I C Lattice3)
    (check:∀ c d i a,F.row d i (axis a) =
      ∑ j ∈ F.active c,F.row c j (axis a)*F.row d i (F.ray j)) :
    F.RowExpansion:=by
  intro c d i p
  let r:Lattice3 →+ ℚ:=∑ j ∈ F.active c,F.row d i (F.ray j) • F.row c j
  have hr (q:Lattice3):r q=∑ j ∈ F.active c,F.row c j q*F.row d i (F.ray j):=by
    simp [r,mul_comm]
  exact (lattice3_ext (f:=F.row d i) (g:=r) (fun a=>(check c d i a).trans (hr _).symm) p).trans
    (hr p)
def entry (k:Fin 3) (p:Lattice3):ℚ:=![(p.1:ℚ),(p.2.1:ℚ),(p.2.2:ℚ)] k
private theorem eval_on_axes (f:Lattice3 →+ ℚ) (p:Lattice3) :
    f p=∑ k,entry k p*f (axis k):=by
  obtain ⟨x,y,z⟩:=p
  have he:(x,y,z)=x • axis 0+y • axis 1+z • axis 2:=by
    ext <;> simp [axis]
  conv_lhs=>rw [he]
  simp only [map_add,map_zsmul]
  simp [Fin.sum_univ_three,entry,zsmul_eq_mul]
theorem rowExpansion_of_inverse (F:ConeRows I C Lattice3)
    (check:∀ c a k,entry k (axis a) =
      ∑ j ∈ F.active c,F.row c j (axis a)*entry k (F.ray j)) :
    F.RowExpansion:=by
  apply F.rowExpansion_of_axes
  intro c d i a
  let f:=F.row d i
  change f (axis a)=∑ j ∈ F.active c,F.row c j (axis a)*f (F.ray j)
  calc
    f (axis a)=∑ k,entry k (axis a)*f (axis k):=eval_on_axes f _
    _=∑ k,(∑ j ∈ F.active c,F.row c j (axis a)*entry k (F.ray j))*f (axis k):=by
      simp_rw [← check c a]
    _=∑ j ∈ F.active c,F.row c j (axis a)*(∑ k,entry k (F.ray j)*f (axis k)):=by
      simp_rw [Finset.sum_mul,Finset.mul_sum,mul_assoc]
      rw [Finset.sum_comm]
    _=∑ j ∈ F.active c,F.row c j (axis a)*f (F.ray j):=by simp_rw [← eval_on_axes]
def Sandwiches:Prop:=∀ c d i,∃ k:C,
  (∀ j ∈ F.active c,F.row c i (F.ray j) ≤ F.row k i (F.ray j)) ∧
  (∀ j ∈ F.active d,F.row k i (F.ray j) ≤ F.row d i (F.ray j))
theorem sandwiches_of_active
    (check:∀ c i,i ∈ F.active c → ∀ d,∃ k:C,
      (∀ j ∈ F.active c,(if j=i then (1:ℚ) else 0) ≤ F.row k i (F.ray j)) ∧
      (∀ j ∈ F.active d,F.row k i (F.ray j) ≤ (if j=i then (1:ℚ) else 0))) :
    F.Sandwiches:=by
  intro c d i
  by_cases hi:i ∈ F.active c
  · obtain ⟨k,hc,hd⟩:=check c i hi d
    exact ⟨k,fun j hj=>(F.dual c j hj i) ▸ hc j hj,
      fun j hj=>(F.dual d j hj i) ▸ hd j hj⟩
  · refine ⟨c,fun _ _=>le_rfl,?_⟩
    intro j hj
    rw [F.inactive c i hi,F.dual d j hj i]
    split_ifs <;> norm_num
theorem compare_on_cone (expand:F.RowExpansion) {c d k:C} {i:I} {p:P}
    (hp:∀ j,0 ≤ F.row c j p)
    (hr:∀ j ∈ F.active c,F.row d i (F.ray j) ≤ F.row k i (F.ray j)) :
    F.row d i p ≤ F.row k i p:=by
  rw [expand c d i p,expand c k i p]
  exact Finset.sum_le_sum fun j hj=>mul_le_mul_of_nonneg_left (hr j hj) (hp j)
theorem sandwich_endpoints (expand:F.RowExpansion) (sand:F.Sandwiches)
    {c d:C} {p q:P} (hp:∀ j,0 ≤ F.row c j p) (hq:∀ j,0 ≤ F.row d j q)
    (i:I):∃ k:C,F.row c i p ≤ F.row k i p ∧ F.row k i q ≤ F.row d i q:=by
  obtain ⟨k,hc,hd⟩:=sand c d i
  exact ⟨k,F.compare_on_cone expand hp hc,F.compare_on_cone expand hq hd⟩
def toFan (expand:F.RowExpansion) (sand:F.Sandwiches):RationalFan I C P where
  toConeRows:=F
  agree c d p hc hd i:=by
    obtain ⟨_,a,b⟩:=F.sandwich_endpoints expand sand hc hd i
    obtain ⟨_,a',b'⟩:=F.sandwich_endpoints expand sand hd hc i
    exact le_antisymm (a.trans b) (a'.trans b')
theorem edge_drop_le (expand:F.RowExpansion) (sand:F.Sandwiches)
    (p q:P) (i:I) (δ:ℚ) (grad:∀ k,F.row k i (p - q) ≤ δ) :
    F.row (F.chart p) i p - F.row (F.chart q) i q ≤ δ:=by
  obtain ⟨k,a,b⟩:=F.sandwich_endpoints expand sand (F.covers p) (F.covers q) i
  have hk:=grad k
  rw [map_sub] at hk
  linarith
end ConeRows
namespace RationalFan
variable (F:RationalFan I C P)
def coord (p:P) (i:I):ℚ:=F.row (F.chart p) i p
theorem coord_eq_row {c:C} {p:P} (hin:∀ j,0 ≤ F.row c j p) (i:I) :
    F.coord p i=F.row c i p:=F.agree _ _ p (F.covers p) hin i
@[simp] theorem coord_zero (i:I):F.coord 0 i=0:=by simp [coord]
theorem coord_sub_ray {p:P} {i:I} (h:1 ≤ F.coord p i) (j:I) :
    F.coord (p - F.ray i) j=F.coord p j - (if i=j then 1 else 0):=by
  let c:=F.chart p
  have pos:0 < F.row c i p:=by change 0 < F.coord p i; linarith
  have mem:i ∈ F.active c:=by
    by_contra hi
    rw [F.inactive c i hi] at pos
    simp at pos
  have ex (k:I):F.row c k (p - F.ray i) =
      F.coord p k - (if i=k then 1 else 0):=by
    rw [map_sub,F.dual c i mem]; rfl
  apply (F.coord_eq_row (c:=c) ?_ j).trans (ex j)
  intro k
  rw [ex]
  split_ifs with hk
  · subst k; linarith
  · simpa [coord] using F.covers p k
def excess (K:ℕ) (p:P) (i:I):ℕ:=⌈F.coord p i⌉₊ - K
def anchor (K:ℕ) (p:P):P:=p - ∑ i,F.excess K p i • F.ray i
def value (K:ℕ) (cost:I → ℕ) (base:S → P → ℕ) (s:S) (p:P):ℕ:=
  base s (F.anchor K p)+∑ i,F.excess K p i*cost i
def rank (p:P):ℕ:=∑ i,⌈F.coord p i⌉₊
private theorem succ_ceil {p:P} {i:I} (h:1 ≤ F.coord p i)
    (j:I):⌈F.coord p j⌉₊=⌈F.coord (p - F.ray i) j⌉₊+(if i=j then 1 else 0):=by
  rw [F.coord_sub_ray h]
  split_ifs with hj
  · subst j
    have hc:0 < ⌈F.coord p i⌉₊:=Nat.lt_ceil.mpr (by norm_num; linarith)
    rw [Nat.ceil_sub_one]; omega
  · simp
theorem excess_sub_ray {K:ℕ} {p:P} {i:I} (h₁:1 ≤ F.coord p i) (h:(K:ℚ) < F.coord p i)
    (j:I):F.excess K p j=F.excess K (p - F.ray i) j+(if i=j then 1 else 0):=by
  have h':=F.succ_ceil h₁ j
  unfold excess
  split_ifs at*with hj
  · subst j
    have hc:K < ⌈F.coord p i⌉₊:=Nat.lt_ceil.mpr (by linarith)
    omega
  · omega
theorem anchor_sub_ray {K:ℕ} {p:P} {i:I} (h₁:1 ≤ F.coord p i) (h:(K:ℚ) < F.coord p i) :
    F.anchor K (p - F.ray i)=F.anchor K p:=by
  unfold anchor
  conv_rhs=>enter [2,2,j]; rw [F.excess_sub_ray h₁ h j,add_nsmul]
  rw [Finset.sum_add_distrib]
  simp only [ite_smul,one_smul,zero_smul,Finset.sum_ite_eq,Finset.mem_univ,if_true]
  abel
theorem value_sub_ray {K:ℕ} (cost:I → ℕ) (base:S → P → ℕ) (s:S)
    {p:P} {i:I} (h₁:1 ≤ F.coord p i) (h:(K:ℚ) < F.coord p i) :
    F.value K cost base s p=F.value K cost base s (p - F.ray i)+cost i:=by
  unfold value
  rw [F.anchor_sub_ray h₁ h]
  conv_lhs=>enter [2,2,j]; rw [F.excess_sub_ray h₁ h j,add_mul]
  rw [Finset.sum_add_distrib]
  simp [ite_mul,add_assoc]
theorem rank_sub_ray {p:P} {i:I} (h₁:1 ≤ F.coord p i) :
    F.rank (p - F.ray i) < F.rank p:=by
  unfold rank
  conv_rhs=>enter [2,j]; rw [F.succ_ceil h₁ j]
  rw [Finset.sum_add_distrib]
  simp
def core (K:ℕ) (δ:I → ℚ) (p:P):Prop:=
  ∀ i,F.coord p i ≤ K+(1:ℚ)+δ i
def coreAt (L:ℕ) (δ:I → ℚ) (p:P):Prop:=
  ∀ i,F.coord p i ≤ (L:ℚ)+δ i
def shift (v:P):S × P ≃ S × P where
  toFun x:=(x.1,x.2 - v)
  invFun x:=(x.1,x.2+v)
  left_inv x:=by simp
  right_inv x:=by simp
theorem periodic_fromRel (R:S → S → P → Prop) (x y:S × P) (v:P) :
    (SimpleGraph.fromRel fun a b:S × P=>R a.1 b.1 (b.2 - a.2)).Adj x y ↔
    (SimpleGraph.fromRel fun a b:S × P=>R a.1 b.1 (b.2 - a.2)).Adj
      (shift v x) (shift v y):=by
  simp only [SimpleGraph.fromRel_adj]
  change _ ↔ _ ∧ (R x.1 y.1 (y.2 - v - (x.2 - v)) ∨ R y.1 x.1 (x.2 - v - (y.2 - v)))
  have cancel (a b:P):a - v - (b - v)=a - b:=by abel
  have neq:(shift v x ≠ shift v y) ↔ x ≠ y:=not_congr (shift v).injective.eq_iff
  rw [cancel,cancel,neq]
theorem reduce_outside_coreAt (G:SimpleGraph (S × P)) (s₀:S) (K L:ℕ) (hK:K ≤ L) (hL:1 ≤ L)
    (δ:I → ℚ) (hδ:∀ i,0 ≤ δ i) (cost:I → ℕ) (base:S → P → ℕ)
    (periodic:∀ x y:S × P,∀ v:P,G.Adj x y ↔ G.Adj (shift v x) (shift v y))
    (variation:∀ x y:S × P,G.Adj x y → ∀ i,
      F.coord x.2 i - F.coord y.2 i ≤ δ i)
    (x:S × P) (outside:¬ F.coreAt L δ x.2) :
    ∃ (T:S × P ≃ S × P) (k:ℕ),
      F.rank (T x).2 < F.rank x.2 ∧ T x ≠ (s₀,0) ∧
      F.value K cost base x.1 x.2=F.value K cost base (T x).1 (T x).2+k ∧
      (∀ y,G.Adj x y ↔ G.Adj (T x) (T y)) ∧
      (∀ y,G.Adj x y →
        F.value K cost base y.1 y.2=F.value K cost base (T y).1 (T y).2+k):=by
  unfold coreAt at outside
  push Not at outside
  obtain ⟨i,hi⟩:=outside
  have hK':(K:ℚ) ≤ L:=by exact_mod_cast hK
  have hL':(1:ℚ) ≤ L:=by exact_mod_cast hL
  have hlarge:(L:ℚ) < F.coord x.2 i:=by have:=hδ i; linarith
  have h₁:1 ≤ F.coord x.2 i:=hL'.trans hlarge.le
  refine ⟨shift (F.ray i),cost i,F.rank_sub_ray h₁,?_,
    F.value_sub_ray cost base x.1 h₁ (hK'.trans_lt hlarge),fun y=>periodic x y (F.ray i),?_⟩
  · intro hr
    have hz:x.2 - F.ray i=0:=congrArg Prod.snd hr
    have hc:=F.coord_sub_ray h₁ i
    rw [hz,F.coord_zero] at hc
    simp only [if_true] at hc
    linarith
  · intro y adj
    have hy:(L:ℚ) < F.coord y.2 i:=by have:=variation x y adj i; linarith
    exact F.value_sub_ray cost base y.1 (hL'.trans hy.le) (hK'.trans_lt hy)
theorem reduce_outside_core (G:SimpleGraph (S × P)) (s₀:S) (K:ℕ)
    (δ:I → ℚ) (hδ:∀ i,0 ≤ δ i) (cost:I → ℕ) (base:S → P → ℕ)
    (periodic:∀ x y:S × P,∀ v:P,G.Adj x y ↔ G.Adj (shift v x) (shift v y))
    (variation:∀ x y:S × P,G.Adj x y → ∀ i,
      F.coord x.2 i - F.coord y.2 i ≤ δ i)
    (x:S × P) (outside:¬ F.core K δ x.2) :
    ∃ (T:S × P ≃ S × P) (k:ℕ),
      F.rank (T x).2 < F.rank x.2 ∧ T x ≠ (s₀,0) ∧
      F.value K cost base x.1 x.2=F.value K cost base (T x).1 (T x).2+k ∧
      (∀ y,G.Adj x y ↔ G.Adj (T x) (T y)) ∧
      (∀ y,G.Adj x y →
        F.value K cost base y.1 y.2=F.value K cost base (T y).1 (T y).2+k):=by
  apply F.reduce_outside_coreAt G s₀ K (K+1) (by omega) (by omega) δ hδ cost base periodic variation x
  simpa only [coreAt,core,Nat.cast_add,Nat.cast_one] using outside
end RationalFan
end OpenMath.A299896
namespace OpenMath.A299896.RationalFan
variable {I C P S:Type*} [Fintype I] [DecidableEq I] [AddCommGroup P]
variable (F:RationalFan I C P)
abbrev AnchorCell:={p:P // ∀ i,F.coord p i ≤ 2}
abbrev Free (a:F.AnchorCell):={i:I // 1 < F.coord a.val i}
private theorem clip (x:ℚ) (hn:0 ≤ x) :
    0 ≤ x - (↑(⌈x⌉₊ - 2):ℚ) ∧ x - (↑(⌈x⌉₊ - 2):ℚ) ≤ 2 ∧
      (0 < ⌈x⌉₊ - 2 → 1 < x - (↑(⌈x⌉₊ - 2):ℚ)):=by
  have lo:=Nat.le_ceil x
  have hi:=Nat.ceil_lt_add_one hn
  by_cases h:⌈x⌉₊ ≤ 2
  · have hx:x ≤ 2:=by exact_mod_cast Nat.ceil_le.mp h
    simp [Nat.sub_eq_zero_of_le h,hn,hx]
  · rw [Nat.cast_sub (by omega:2 ≤ ⌈x⌉₊)]
    push_cast
    constructor
    · linarith
    constructor
    · linarith
    · intro _
      linarith
private theorem active_of_pos {p:P} {i:I} (hp:0 < F.coord p i):i ∈ F.active (F.chart p):=by
  by_contra hh
  rw [coord,F.inactive _ _ hh] at hp
  simp at hp
private theorem row_steps (c:C) (steps:I → ℕ) (valid:∀ i,steps i ≠ 0 → i ∈ F.active c)
    (j:I):F.row c j (∑ i,steps i • F.ray i)=(steps j:ℚ):=by
  rw [map_sum]
  have each (i:I):F.row c j (steps i • F.ray i)=if i=j then (steps i:ℚ) else 0:=by
    by_cases hz:steps i=0
    · simp [hz]
    · simp only [map_nsmul,F.dual c i (valid i hz) j]
      split_ifs <;> simp
  simp_rw [each]
  simp
theorem coord_anchor_two (p:P) (i:I) :
    F.coord (F.anchor 2 p) i=F.coord p i - ↑(F.excess 2 p i):=by
  have ok (j:I) (hj:F.excess 2 p j ≠ 0):j ∈ F.active (F.chart p):=by
    apply F.active_of_pos
    have hs:0 < ⌈F.coord p j⌉₊:=by unfold excess at hj; omega
    exact Nat.ceil_pos.mp hs
  have hrow (j:I):F.row (F.chart p) j (F.anchor 2 p) =
      F.coord p j - ↑(F.excess 2 p j):=by
    rw [anchor,map_sub,F.row_steps _ _ ok]; rfl
  refine (F.coord_eq_row (c:=F.chart p) ?_ i).trans (hrow i)
  intro j
  rw [hrow]
  exact (clip _ (F.covers p j)).1
def cell (p:P):F.AnchorCell:=
  ⟨F.anchor 2 p,fun i=>by rw [F.coord_anchor_two]; exact (clip _ (F.covers p i)).2.1⟩
theorem excess_free {p:P} {i:I} (hi:F.excess 2 p i ≠ 0):1 < F.coord (F.cell p).val i:=by
  change 1 < F.coord (F.anchor 2 p) i
  rw [F.coord_anchor_two]
  exact (clip _ (F.covers p i)).2.2 (Nat.pos_of_ne_zero hi)
noncomputable def spread (a:F.AnchorCell) (k:F.Free a → ℕ) (i:I):ℕ:=
  if h:1 < F.coord a.val i then k ⟨i,h⟩ else 0
noncomputable def lift (a:F.AnchorCell) (k:F.Free a → ℕ):P:=
  a.val+∑ i,F.spread a k i • F.ray i
theorem coord_lift (a:F.AnchorCell) (k:F.Free a → ℕ) (i:I) :
    F.coord (F.lift a k) i=F.coord a.val i+↑(F.spread a k i):=by
  have ok (j:I) (hj:F.spread a k j ≠ 0):j ∈ F.active (F.chart a.val):=by
    unfold spread at hj
    split at hj <;> rename_i hh
    · apply F.active_of_pos; linarith
    · contradiction
  have hrow (j:I):F.row (F.chart a.val) j (F.lift a k) =
      F.coord a.val j+↑(F.spread a k j):=by
    rw [lift,map_add,F.row_steps _ _ ok]; rfl
  refine (F.coord_eq_row (c:=F.chart a.val) ?_ i).trans (hrow i)
  intro j
  rw [hrow]
  exact add_nonneg (F.covers a.val j) (Nat.cast_nonneg _)
theorem excess_lift (a:F.AnchorCell) (k:F.Free a → ℕ) (i:I) :
    F.excess 2 (F.lift a k) i=F.spread a k i:=by
  have nonneg:0 ≤ F.coord a.val i:=F.covers a.val i
  rw [excess,F.coord_lift,Nat.ceil_add_natCast nonneg]
  have hi:⌈F.coord a.val i⌉₊ ≤ 2:=Nat.ceil_le.mpr (by exact_mod_cast a.property i)
  by_cases hf:1 < F.coord a.val i
  · have hb:1 < ⌈F.coord a.val i⌉₊:=Nat.lt_ceil.mpr (by exact_mod_cast hf)
    omega
  · simp [spread,hf,Nat.sub_eq_zero_of_le hi]
theorem cell_lift (a:F.AnchorCell) (k:F.Free a → ℕ):F.cell (F.lift a k)=a:=by
  apply Subtype.ext
  change F.lift a k - ∑ i,F.excess 2 (F.lift a k) i • F.ray i=_
  simp_rw [F.excess_lift]
  simp [lift]
private theorem congr_free_val {a b:F.AnchorCell} (e:a=b) {i:F.Free a} {j:F.Free b}
    (h:HEq i j):i.val=j.val:=by
  subst b
  exact congrArg Subtype.val (eq_of_heq h)
noncomputable def chartEquiv:P ≃ Σ a:F.AnchorCell,(F.Free a → ℕ) where
  toFun p:=⟨F.cell p,fun i=>F.excess 2 p i.val⟩
  invFun y:=F.lift y.1 y.2
  left_inv p:=by
    change F.anchor 2 p+∑ i,F.spread (F.cell p) _ i • F.ray i=p
    have hs (i:I):F.spread (F.cell p) (fun j=>F.excess 2 p j.val) i=F.excess 2 p i:=by
      by_cases h:1 < F.coord (F.cell p).val i
      · simp [spread,h]
      · have hz:F.excess 2 p i=0:=by by_contra hh; exact h (F.excess_free hh)
        simp [spread,h,hz]
    simp_rw [hs]
    simp [anchor]
  right_inv:=by
    rintro ⟨a,k⟩
    have he:=F.cell_lift a k
    apply Sigma.ext he
    apply Function.hfunext
    · exact congrArg (fun b=>F.Free b) he
    · intro i j hij
      have hv:i.val=j.val:=F.congr_free_val he hij
      apply heq_of_eq
      change F.excess 2 (F.lift a k) i.val=k j
      rw [hv,F.excess_lift]
      rw [spread,dif_pos j.property]
private def packLabel {A B:Type*} (f:A → Type*) :
    B × (Σ a,f a) ≃ Σ ab:B × A,f ab.2 where
  toFun x:=⟨(x.1,x.2.1),x.2.2⟩
  invFun x:=(x.1.1,⟨x.1.2,x.2⟩)
  left_inv _:=rfl
  right_inv _:=rfl
noncomputable def labeled (ds:S × F.AnchorCell → List ℕ)
    (axes:∀ a,Fin (ds a).length ≃ F.Free a.2) :
    S × P ≃ Σ a,(Fin (ds a).length → ℕ):=
  ((Equiv.refl S).prodCongr F.chartEquiv).trans <|
    (packLabel (fun a:F.AnchorCell=>F.Free a → ℕ)).trans <|
      Equiv.sigmaCongrRight (fun a=>(axes a).symm.arrowCongr (Equiv.refl ℕ))
theorem value_eq_weight (cost:I → ℕ) (base:S → P → ℕ)
    (ds:S × F.AnchorCell → List ℕ) (axes:∀ a,Fin (ds a).length ≃ F.Free a.2)
    (hcost:∀ a j,cost (axes a j).val=(ds a).get j) (x:S × P) :
    F.value 2 cost base x.1 x.2 =
      base (F.labeled ds axes x).1.1 (F.labeled ds axes x).1.2.val +
      ChartCount.weight (ds (F.labeled ds axes x).1) (F.labeled ds axes x).2:=by
  let a:S × F.AnchorCell:=(x.1,F.cell x.2)
  let f:I → ℕ:=fun i=>F.excess 2 x.2 i*cost i
  let p:I → Prop:=fun i=>1 < F.coord (F.cell x.2).val i
  classical
  have hs:∑ i,f i=∑ i ∈ Finset.univ.filter p,f i:=by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i _ hi
    have hh:F.excess 2 x.2 i=0:=by
      by_contra bad
      exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i,F.excess_free bad⟩)
    simp [f,hh]
  have hf:∑ i ∈ Finset.univ.filter p,f i=∑ i:F.Free a.2,f i.val:=
    Finset.sum_subtype _ (by intro i; simp [p,a]) f
  change _+∑ i,f i=_+∑ j:Fin (ds a).length,(ds a).get j*F.excess 2 x.2 (axes a j).val
  congr 1
  rw [hs,hf,←(axes a).sum_comp (fun j=>f j.val)]
  exact Finset.sum_congr rfl fun j _=>by simp [f,hcost,mul_comm]
end OpenMath.A299896.RationalFan
namespace OpenMath.A299896.BarData
abbrev Vec:=ℤ × ℤ × ℤ
abbrev Three (α:Type):=α × α × α
def pick {α:Type} (data:Three α) (j:Fin 3):α:=
  if j.val=0 then data.1 else if j.val=1 then data.2.1 else data.2.2
def dot (a b:Vec):ℤ:=a.1*b.1+a.2.1*b.2.1+a.2.2*b.2.2
structure RayEntry where
  vector:Vec
  cost:ℕ
  delta:ℕ
  deriving Inhabited
structure ConeEntry where
  rays:Three (Fin 66)
  rows:Three Vec
  support:Vec
  facets:Three (Fin 128 × ℕ × ℕ)
  deriving Inhabited
def rayTable:Array RayEntry:=#[
  ⟨(-4,1,1),26,1⟩,
  ⟨(-4,1,3),26,1⟩,
  ⟨(-4,3,1),26,1⟩,
  ⟨(-4,3,3),26,1⟩,
  ⟨(-2,-1,-1),26,1⟩,
  ⟨(-2,-1,3),26,1⟩,
  ⟨(-2,0,1),14,2⟩,
  ⟨(-2,1,0),14,2⟩,
  ⟨(-2,1,1),12,2⟩,
  ⟨(-2,1,2),14,2⟩,
  ⟨(-2,2,1),14,2⟩,
  ⟨(-2,3,-1),26,1⟩,
  ⟨(-2,3,3),26,1⟩,
  ⟨(-1,-1,0),14,2⟩,
  ⟨(-1,-1,1),14,1⟩,
  ⟨(-1,0,-1),14,2⟩,
  ⟨(-1,0,0),8,3⟩,
  ⟨(-1,0,1),8,3⟩,
  ⟨(-1,0,2),14,1⟩,
  ⟨(-1,1,-1),14,1⟩,
  ⟨(-1,1,0),8,3⟩,
  ⟨(-1,1,1),8,3⟩,
  ⟨(-1,1,2),14,2⟩,
  ⟨(-1,2,0),14,1⟩,
  ⟨(-1,2,1),14,2⟩,
  ⟨(0,-3,-1),26,1⟩,
  ⟨(0,-3,1),26,1⟩,
  ⟨(0,-1,-3),26,1⟩,
  ⟨(0,-1,-1),12,2⟩,
  ⟨(0,-1,0),8,3⟩,
  ⟨(0,-1,1),12,2⟩,
  ⟨(0,-1,3),26,1⟩,
  ⟨(0,0,-1),8,3⟩,
  ⟨(0,0,1),8,3⟩,
  ⟨(0,1,-3),26,1⟩,
  ⟨(0,1,-1),12,2⟩,
  ⟨(0,1,0),8,3⟩,
  ⟨(0,1,1),12,2⟩,
  ⟨(0,1,3),26,1⟩,
  ⟨(0,3,-1),26,1⟩,
  ⟨(0,3,1),26,1⟩,
  ⟨(1,-2,-1),14,2⟩,
  ⟨(1,-2,0),14,1⟩,
  ⟨(1,-1,-2),14,2⟩,
  ⟨(1,-1,-1),8,3⟩,
  ⟨(1,-1,0),8,3⟩,
  ⟨(1,-1,1),14,1⟩,
  ⟨(1,0,-2),14,2⟩,
  ⟨(1,0,-1),8,3⟩,
  ⟨(1,0,0),8,3⟩,
  ⟨(1,0,1),14,2⟩,
  ⟨(1,1,-1),14,2⟩,
  ⟨(1,1,0),14,1⟩,
  ⟨(2,-3,-3),26,1⟩,
  ⟨(2,-3,1),26,1⟩,
  ⟨(2,-2,-1),14,2⟩,
  ⟨(2,-1,-2),14,2⟩,
  ⟨(2,-1,-1),12,2⟩,
  ⟨(2,-1,0),14,2⟩,
  ⟨(2,0,-1),14,2⟩,
  ⟨(2,1,-3),26,1⟩,
  ⟨(2,1,1),26,1⟩,
  ⟨(4,-3,-3),26,1⟩,
  ⟨(4,-3,-1),26,1⟩,
  ⟨(4,-1,-3),26,1⟩,
  ⟨(4,-1,-1),26,1⟩]
def coneTable:Array ConeEntry:=#[
  ⟨(44,55,41),((0,4,-8),(4,0,4),(-4,-4,0)),(0,-1504,-494),((57,245,4),(4,126,1),(3,126,1))⟩,
  ⟨(15,7,19),((-2,-4,-2),(-2,0,2),(2,4,-2)),(-1753,-4,-1749),((66,249,2),(2,249,2),(26,245,2))⟩,
  ⟨(15,19,32),((-4,-4,0),(0,4,0),(4,0,-4)),(-1504,-4,-1998),((62,128,1),(8,125,1),(1,249,4))⟩,
  ⟨(62,55,44),((4,4,0),(0,-4,4),(-12,-8,-8)),(504,-1000,-494),((0,126,1),(61,253,2),(53,247,4))⟩,
  ⟨(53,44,41),((-4,0,-4),(12,4,4),(0,-4,4)),(-504,-1504,-998),((0,126,1),(40,247,4),(5,253,2))⟩,
  ⟨(53,43,44),((-4,-4,0),(0,4,-4),(12,4,4)),(-504,-998,-1504),((60,126,1),(4,253,2),(49,247,4))⟩,
  ⟨(3,21,10),((-4,-4,0),(12,8,8),(0,4,-4)),(-504,996,498),((74,127,1),(44,249,4),(45,249,2))⟩,
  ⟨(27,32,43),((-4,-4,0),(4,12,-4),(4,0,0)),(-998,-504,-1998),((9,126,1),(49,247,4),(8,253,2))⟩,
  ⟨(27,15,32),((0,-4,0),(-4,0,0),(4,12,-4)),(-1504,-504,-1998),((2,125,1),(7,253,2),(51,247,4))⟩,
  ⟨(47,43,32),((4,4,0),(0,-4,0),(-8,0,-4)),(-494,0,-1998),((7,126,1),(20,127,1),(19,247,4))⟩,
  ⟨(46,50,33),((0,-4,0),(4,4,0),(-4,0,4)),(1504,4,1998),((38,125,1),(29,128,1),(11,249,4))⟩,
  ⟨(46,58,50),((-2,-4,2),(2,0,-2),(2,4,2)),(1753,4,1749),((58,245,2),(10,249,2),(13,249,2))⟩,
  ⟨(46,54,45),((4,4,4),(-4,-4,0),(8,4,-4)),(996,-1002,1500),((15,249,2),(13,127,1),(112,62,1))⟩,
  ⟨(46,45,58),((0,0,4),(-4,-8,-4),(4,4,0)),(1504,-494,1500),((56,125,1),(11,249,4),(12,127,1))⟩,
  ⟨(63,45,55),((4,4,0),(-4,-8,8),(-4,-4,-4)),(998,-1000,494),((16,125,1),(53,247,4),(56,253,2))⟩,
  ⟨(42,45,54),((-4,-4,-4),(8,4,-4),(0,0,4)),(498,-1500,1002),((12,249,2),(117,62,1),(16,127,1))⟩,
  ⟨(42,55,45),((-4,-4,0),(0,0,-4),(8,4,8)),(498,-1500,494),((14,125,1),(15,127,1),(57,249,4))⟩,
  ⟨(49,58,65),((4,8,8),(0,-4,4),(0,0,-4)),(1998,494,1000),((54,247,4),(79,253,2),(58,126,1))⟩,
  ⟨(52,61,49),((0,4,-4),(0,0,4),(4,-4,-4)),(1998,1500,1006),((59,249,2),(80,128,1),(64,62,1))⟩,
  ⟨(56,43,47),((4,0,2),(-4,-4,-2),(0,4,-2)),(0,0,-1751),((9,247,2),(21,247,2),(60,247,2))⟩,
  ⟨(34,47,32),((0,4,0),(4,0,0),(-8,-12,-4)),(-494,508,-1998),((9,127,1),(62,249,2),(90,123,2))⟩,
  ⟨(48,56,47),((8,8,4),(0,-4,0),(-4,0,-4)),(494,494,-1504),((19,247,4),(34,126,1),(107,126,1))⟩,
  ⟨(20,2,10),((4,8,-8),(-4,-4,0),(4,4,4)),(-1002,996,-498),((44,249,4),(67,126,1),(65,251,2))⟩,
  ⟨(11,19,20),((4,4,0),(-4,-4,-4),(-8,-4,4)),(-992,1006,-1500),((66,128,1),(68,247,2),(83,62,1))⟩,
  ⟨(36,40,52),((-4,4,-12),(0,0,4),(4,0,0)),(1500,1998,508),((63,62,1),(28,128,1),(32,249,2))⟩,
  ⟨(36,39,23),((8,4,12),(0,0,-4),(-4,0,0)),(498,1998,-508),((85,62,1),(31,128,1),(27,249,2))⟩,
  ⟨(16,7,15),((-4,-8,4),(0,4,0),(0,0,-4)),(-1998,-494,-1504),((1,245,4),(69,126,1),(98,126,1))⟩,
  ⟨(51,39,36),((4,0,0),(-4,0,-4),(8,4,12)),(996,1998,-508),((25,249,2),(28,126,1),(88,123,2))⟩,
  ⟨(51,36,52),((0,0,-4),(-4,4,0),(4,0,4)),(1500,1998,-4),((24,128,1),(81,249,4),(27,126,1))⟩,
  ⟨(31,46,33),((-4,-4,0),(4,0,0),(8,12,4)),(992,-508,1998),((10,128,1),(92,247,2),(113,123,2))⟩,
  ⟨(24,23,10),((4,2,4),(0,2,-4),(-4,-2,0)),(4,1751,4),((67,251,2),(74,247,2),(31,247,2))⟩,
  ⟨(24,36,23),((0,0,4),(8,4,0),(-4,0,-4)),(498,1998,4),((25,128,1),(30,247,4),(32,126,1))⟩,
  ⟨(24,40,36),((-4,0,0),(4,0,4),(-4,4,-12)),(1002,1998,508),((24,249,2),(31,126,1),(122,123,2))⟩,
  ⟨(60,51,48),((-4,0,-4),(4,4,4),(8,-4,4)),(1000,1504,-998),((82,126,1),(34,253,2),(88,62,1))⟩,
  ⟨(60,48,47),((0,4,0),(8,-4,4),(-4,-4,-4)),(494,998,-1504),((21,126,1),(90,62,1),(33,253,2))⟩,
  ⟨(14,29,26),((-4,0,0),(-8,-4,-12),(4,0,4)),(-992,-1998,508),((77,247,2),(119,123,2),(93,128,1))⟩,
  ⟨(5,18,17),((0,-4,0),(4,4,4),(-8,4,-4)),(-498,-1006,1500),((91,127,1),(108,247,2),(115,123,2))⟩,
  ⟨(38,22,33),((4,4,0),(-4,0,0),(-4,-12,4)),(998,504,1998),((109,125,1),(38,253,2),(124,247,4))⟩,
  ⟨(38,33,50),((0,4,0),(-4,-12,4),(4,0,0)),(1504,504,1998),((10,125,1),(126,62,1),(37,253,2))⟩,
  ⟨(53,25,28),((2,0,0),(0,-2,2),(-6,2,-6)),(-1254,-1748,-1254),((46,247,1),(48,247,1),(40,3,2))⟩,
  ⟨(53,41,25),((-1,1,-3),(6,-2,6),(-3,-1,-1)),(-1245,-1751,-1245),((76,247,1),(39,3,2),(4,247,1))⟩,
  ⟨(3,8,1),((2,2,2),(-6,0,-8),(0,-2,2)),(-1254,0,494),((100,247,1),(42,1,2),(43,247,1))⟩,
  ⟨(3,1,9),((-1,2,-2),(-3,-2,-2),(6,0,8)),(-1251,0,498),((72,249,1),(45,249,1),(41,1,2))⟩,
  ⟨(3,2,8),((2,2,2),(0,2,-2),(-6,-8,0)),(-1254,494,0),((96,247,1),(41,247,1),(44,1,2))⟩,
  ⟨(3,10,2),((-1,-2,2),(6,8,0),(-3,-2,-2)),(-1251,498,0),((22,249,1),(43,1,2),(6,249,1))⟩,
  ⟨(3,9,21),((-4,0,-4),(0,-4,4),(12,8,8)),(-504,498,996),((111,127,1),(6,249,2),(42,249,4))⟩,
  ⟨(4,28,25),((-2,0,0),(2,2,-6),(0,-2,2)),(-1748,-1748,-1254),((39,247,1),(47,3,2),(50,247,1))⟩,
  ⟨(4,25,13),((-1,1,-3),(1,-1,-1),(-2,-2,6)),(-1751,-1751,-1245),((78,247,1),(70,247,1),(46,3,2))⟩,
  ⟨(27,53,28),((0,2,-2),(2,0,0),(-6,-6,2)),(-1254,-1254,-1748),((39,247,1),(50,247,1),(49,3,2))⟩,
  ⟨(27,43,53),((-3,-1,-1),(6,6,-2),(-1,-3,1)),(-1245,-1245,-1751),((5,247,1),(48,3,2),(7,247,1))⟩,
  ⟨(27,28,4),((0,2,-2),(2,-6,2),(-2,0,0)),(-1748,-1254,-1748),((46,247,1),(51,3,2),(48,247,1))⟩,
  ⟨(27,4,15),((1,-1,-1),(-1,-3,1),(-2,6,-2)),(-1751,-1245,-1751),((69,247,1),(8,247,1),(50,3,2))⟩,
  ⟨(63,62,57),((0,-2,2),(-2,-2,-2),(6,8,0)),(1254,-494,0),((105,247,1),(55,247,1),(53,3,2))⟩,
  ⟨(63,55,62),((3,2,2),(-6,-8,0),(1,2,-2)),(1245,-506,0),((3,247,1),(52,3,2),(14,247,1))⟩,
  ⟨(63,65,58),((-1,-2,-2),(1,2,-2),(2,0,8)),(1751,0,506),((17,247,1),(56,247,1),(55,3,2))⟩,
  ⟨(63,57,65),((0,-2,2),(-2,0,-8),(2,2,2)),(1748,0,494),((102,247,1),(54,3,2),(52,247,1))⟩,
  ⟨(63,58,45),((0,0,-4),(4,4,4),(-4,-8,8)),(1504,-494,1000),((13,125,1),(14,253,2),(54,247,4))⟩,
  ⟨(42,41,55),((0,-2,4),(-4,-2,-4),(4,2,0)),(0,-1749,-4),((0,245,2),(16,249,2),(75,249,2))⟩,
  ⟨(49,50,58),((4,8,-4),(0,0,4),(0,-4,0)),(1998,494,1504),((11,245,4),(17,126,1),(59,127,1))⟩,
  ⟨(49,61,50),((4,-4,-4),(0,4,0),(0,-4,4)),(1998,1002,1504),((126,123,2),(58,127,1),(18,249,2))⟩,
  ⟨(56,44,43),((4,4,0),(0,-8,4),(-4,0,-4)),(0,-494,-1504),((5,126,1),(19,247,4),(61,126,1))⟩,
  ⟨(56,62,44),((0,4,-4),(4,0,4),(-12,-8,-8)),(504,-494,-1000),((3,253,2),(60,126,1),(106,247,4))⟩,
  ⟨(34,32,19),((4,4,0),(-8,-12,-4),(-4,0,0)),(-992,508,-1998),((2,128,1),(84,62,1),(20,249,2))⟩,
  ⟨(37,52,40),((2,-2,6),(4,0,0),(-2,2,-2)),(1748,1750,1252),((24,124,1),(121,247,2),(64,1,1))⟩,
  ⟨(37,61,52),((-2,2,2),(2,-2,2),(0,4,-4)),(1750,1748,1254),((18,124,1),(63,1,1),(127,247,2))⟩,
  ⟨(20,7,2),((4,8,-8),(-4,-4,-4),(0,0,4)),(-1504,494,-1000),((97,247,4),(22,251,2),(66,125,1))⟩,
  ⟨(20,19,7),((4,8,4),(0,0,-4),(-4,-4,0)),(-1504,494,-1500),((1,249,4),(65,125,1),(23,128,1))⟩,
  ⟨(23,20,10),((4,4,0),(-8,-4,-8),(0,0,4)),(-498,1500,-498),((22,126,1),(30,251,4),(68,127,1))⟩,
  ⟨(23,11,20),((4,4,4),(0,0,-4),(-8,-4,4)),(-498,1500,-1006),((23,247,2),(67,127,1),(86,62,1))⟩,
  ⟨(16,15,4),((-4,4,4),(0,4,-4),(0,-4,0)),(-1998,-998,-1504),((51,247,4),(70,253,2),(26,126,1))⟩,
  ⟨(16,4,13),((-4,4,4),(0,0,-4),(0,-4,4)),(-1998,-1504,-998),((47,247,4),(71,126,1),(69,253,2))⟩,
  ⟨(16,13,6),((-4,4,-8),(0,-4,0),(0,0,4)),(-1998,-1504,-494),((94,245,4),(101,126,1),(70,126,1))⟩,
  ⟨(17,9,1),((4,-8,8),(4,4,4),(-4,0,-4)),(-1002,-498,996),((42,249,4),(73,251,2),(91,126,1))⟩,
  ⟨(17,1,6),((4,-8,8),(0,4,0),(-4,-4,-4)),(-1504,-1000,494),((99,247,4),(95,125,1),(72,251,2))⟩,
  ⟨(24,10,21),((4,4,0),(-4,0,-4),(0,-4,8)),(4,1504,498),((6,127,1),(123,125,1),(30,247,4))⟩,
  ⟨(29,41,42),((-8,-4,0),(0,0,-4),(4,0,4)),(-498,-1998,-4),((57,249,4),(77,128,1),(76,125,1))⟩,
  ⟨(29,25,41),((4,-4,12),(-4,0,-4),(4,0,0)),(-998,-1998,-504),((40,247,4),(75,125,1),(78,253,2))⟩,
  ⟨(29,42,26),((-8,-4,-12),(4,0,0),(0,0,4)),(-498,-1998,508),((116,123,2),(35,247,2),(75,128,1))⟩,
  ⟨(29,13,25),((4,-4,12),(-4,0,0),(0,0,-4)),(-1504,-1998,-504),((47,247,4),(76,253,2),(93,125,1))⟩,
  ⟨(59,49,65),((0,4,-4),(4,8,8),(0,-4,0)),(1998,1000,494),((17,253,2),(103,247,4),(80,125,1))⟩,
  ⟨(59,52,49),((0,0,-4),(0,4,0),(4,-4,8)),(1998,1500,494),((18,128,1),(79,125,1),(81,249,4))⟩,
  ⟨(59,51,52),((2,-2,0),(-2,2,-4),(2,2,4)),(1749,1749,-4),((28,249,2),(80,249,2),(82,245,2))⟩,
  ⟨(59,48,51),((4,0,4),(-4,-4,-8),(0,4,0)),(1504,1504,-494),((33,126,1),(81,245,4),(104,126,1))⟩,
  ⟨(35,19,11),((4,2,-2),(-4,-4,-4),(0,2,2)),(-496,1254,-1748),((23,124,1),(86,247,2),(84,1,1))⟩,
  ⟨(35,34,19),((4,6,2),(0,-2,-2),(-4,0,0)),(-496,1252,-1750),((62,124,1),(83,1,1),(89,247,2))⟩,
  ⟨(35,23,39),((-4,-2,-6),(-4,0,0),(4,2,2)),(2,1750,-1252),((25,124,1),(87,247,2),(86,1,1))⟩,
  ⟨(35,11,23),((4,2,-2),(-4,-2,-2),(4,4,4)),(-2,1748,-1254),((68,124,1),(85,1,1),(83,247,2))⟩,
  ⟨(60,35,39),((2,0,0),(-8,-2,-6),(2,2,2)),(496,1750,-1252),((85,247,1),(88,1,1),(89,249,1))⟩,
  ⟨(60,39,51),((-2,-1,-3),(-2,1,-1),(8,2,6)),(504,1752,-1246),((27,246,1),(33,248,1),(87,1,1))⟩,
  ⟨(60,34,35),((2,0,0),(-2,-2,-2),(0,6,2)),(-2,1252,-1750),((84,247,1),(87,249,1),(90,1,1))⟩,
  ⟨(60,47,34),((2,3,1),(0,-6,-2),(-2,1,-1)),(-2,1246,-1752),((20,246,1),(89,1,1),(34,248,1))⟩,
  ⟨(18,9,17),((4,0,4),(0,4,0),(-8,-8,-4)),(-498,-498,1500),((72,126,1),(36,127,1),(110,251,4))⟩,
  ⟨(18,31,33),((-4,0,0),(0,-4,0),(8,12,4)),(498,-508,1998),((29,247,2),(109,128,1),(114,123,2))⟩,
  ⟨(14,13,29),((0,0,4),(-4,0,-4),(4,-4,0)),(-1504,-1998,-4),((78,125,1),(35,128,1),(94,249,4))⟩,
  ⟨(14,6,13),((2,-2,4),(-2,2,0),(-2,-2,-4)),(-1753,-1749,-4),((71,245,2),(93,249,2),(95,249,2))⟩,
  ⟨(14,17,6),((0,-4,0),(4,4,8),(-4,0,-4)),(-1504,-1500,494),((73,125,1),(94,249,4),(108,128,1))⟩,
  ⟨(0,8,2),((-2,-2,-2),(2,0,8),(0,2,-2)),(-1748,0,-494),((43,247,1),(97,3,2),(100,247,1))⟩,
  ⟨(0,2,7),((-1,-2,2),(1,2,2),(-2,0,-8)),(-1751,0,-506),((65,247,1),(98,247,1),(96,3,2))⟩,
  ⟨(0,7,16),((0,0,4),(0,4,-4),(-4,-8,-8)),(-1998,-494,-1000),((26,126,1),(101,253,2),(97,247,4))⟩,
  ⟨(0,6,1),((-1,2,-2),(-2,-8,0),(1,2,2)),(-1751,-506,0),((73,247,1),(100,3,2),(101,247,1))⟩,
  ⟨(0,1,8),((-2,-2,-2),(0,-2,2),(2,8,0)),(-1748,-494,0),((41,247,1),(96,247,1),(99,3,2))⟩,
  ⟨(0,16,6),((0,4,0),(-4,-8,-8),(0,-4,4)),(-1998,-1000,-494),((71,126,1),(99,247,4),(98,253,2))⟩,
  ⟨(64,65,57),((0,2,-2),(2,2,2),(-2,-8,0)),(1748,494,0),((55,247,1),(105,247,1),(103,3,2))⟩,
  ⟨(64,59,65),((-1,-2,-2),(2,8,0),(1,-2,2)),(1751,506,0),((79,247,1),(102,3,2),(104,247,1))⟩,
  ⟨(64,48,59),((0,-4,0),(-4,8,-8),(4,4,4)),(1504,1000,-494),((82,126,1),(103,247,4),(107,253,2))⟩,
  ⟨(64,57,62),((0,2,-2),(6,0,8),(-2,-2,-2)),(1254,0,-494),((52,247,1),(106,3,2),(102,247,1))⟩,
  ⟨(64,62,56),((3,2,2),(1,-2,2),(-6,0,-8)),(1245,0,-506),((61,247,1),(107,247,1),(105,3,2))⟩,
  ⟨(64,56,48),((4,0,4),(-4,-4,-4),(-4,8,-8)),(998,494,-1000),((21,126,1),(104,253,2),(106,247,4))⟩,
  ⟨(5,17,14),((4,0,4),(-8,4,-4),(-4,-4,-4)),(-992,-1500,1006),((95,128,1),(118,123,2),(36,247,2))⟩,
  ⟨(22,18,33),((0,4,0),(-4,-4,0),(8,0,4)),(498,4,1998),((92,128,1),(37,125,1),(110,247,4))⟩,
  ⟨(22,9,18),((4,4,2),(-4,0,-2),(0,-4,2)),(4,4,1751),((91,251,2),(109,247,2),(111,247,2))⟩,
  ⟨(22,21,9),((4,0,4),(0,8,-4),(-4,-4,0)),(4,498,1504),((45,127,1),(110,247,4),(120,125,1))⟩,
  ⟨(30,54,46),((-4,-2,2),(0,-2,-2),(4,4,4)),(500,-1250,1748),((12,124,1),(113,2,1),(117,249,2))⟩,
  ⟨(30,46,31),((-4,-6,-2),(4,0,0),(0,2,2)),(500,-1246,1752),((29,123,1),(114,247,2),(112,2,1))⟩,
  ⟨(30,31,18),((-4,-6,-2),(4,2,2),(-4,0,0)),(6,-1246,1752),((92,123,1),(115,3,1),(113,247,2))⟩,
  ⟨(30,18,5),((4,-2,2),(4,4,4),(-4,-2,-2)),(-6,-1252,1746),((36,123,1),(118,247,2),(114,3,1))⟩,
  ⟨(30,26,42),((4,2,6),(-4,-2,-2),(4,0,0)),(-6,-1752,1246),((77,123,1),(117,2,1),(119,247,2))⟩,
  ⟨(30,42,54),((-4,-2,2),(-4,-4,-4),(4,2,2)),(2,-1748,1250),((15,124,1),(112,249,2),(116,2,1))⟩,
  ⟨(30,5,14),((4,-2,2),(0,2,2),(-4,-4,-4)),(-500,-1746,1252),((108,123,1),(119,3,1),(115,247,2))⟩,
  ⟨(30,14,26),((4,2,6),(-4,0,0),(0,-2,-2)),(-500,-1752,1246),((35,123,1),(116,247,2),(118,3,1))⟩,
  ⟨(12,21,22),((4,4,0),(-12,-4,-4),(0,-4,4)),(504,998,1504),((111,125,1),(124,247,4),(123,253,2))⟩,
  ⟨(12,37,40),((-2,0,0),(6,-2,6),(0,2,-2)),(1254,1750,1252),((63,247,1),(122,1,1),(125,248,1))⟩,
  ⟨(12,40,24),((1,-1,3),(3,1,1),(-6,2,-6)),(1248,1752,1246),((32,246,1),(123,248,1),(121,1,1))⟩,
  ⟨(12,24,21),((4,0,4),(0,4,-4),(-12,-4,-4)),(504,1504,998),((74,125,1),(120,253,2),(122,62,1))⟩,
  ⟨(38,12,22),((3,1,1),(1,3,-1),(-6,-6,2)),(1245,1245,1751),((120,247,1),(37,247,1),(125,3,2))⟩,
  ⟨(38,37,12),((0,-2,2),(6,6,-2),(-2,0,0)),(1254,1254,1748),((121,248,1),(124,3,2),(127,248,1))⟩,
  ⟨(38,50,61),((-1,1,1),(2,-6,2),(1,3,-1)),(1752,1248,1750),((59,246,1),(127,1,1),(38,248,1))⟩,
  ⟨(38,61,37),((0,-2,2),(2,0,0),(-2,6,-2)),(1750,1254,1748),((64,247,1),(125,248,1),(126,1,1))⟩]
def ray (i:Fin 66):Vec:=(rayTable[i.val]!).vector
def length (i:Fin 66):ℕ:=(rayTable[i.val]!).cost
def variation (i:Fin 66):ℕ:=(rayTable[i.val]!).delta
def activeRay (c:Fin 128) (j:Fin 3):Fin 66:=pick (coneTable[c.val]!).rays j
def row4 (c:Fin 128) (j:Fin 3):Vec:=pick (coneTable[c.val]!).rows j
def support (c:Fin 128):Vec:=(coneTable[c.val]!).support
def facet (c:Fin 128) (j:Fin 3):Fin 128 × ℕ × ℕ:=pick (coneTable[c.val]!).facets j
def hasPoint (c:Fin 128) (p:Vec):Bool:=
  decide (0 ≤ dot (row4 c 0) p) && decide (0 ≤ dot (row4 c 1) p) &&
  decide (0 ≤ dot (row4 c 2) p)
def chart (p:Vec):Fin 128:=
  ((List.finRange 128).find? (fun c=>hasPoint c p)).getD 0
def shiftCount (u:ℤ):ℕ:=((u+3)/4 - 2).toNat
def shiftVector (v:Vec) (n:ℕ):Vec:=
  ((n:ℤ)*v.1,(n:ℤ)*v.2.1,(n:ℤ)*v.2.2)
def foldIn (c:Fin 128) (p:Vec):Vec × ℕ × Bool:=
  let i:=activeRay c
  let u:=fun j=>dot (row4 c j) p
  let n:=fun j=>shiftCount (u j)
  let step:=fun j=>shiftVector (ray (i j)) (n j)
  let cost:=fun j=>n j*length (i j)
  let inside:=fun j=>decide (u j ≤ 4*(3+(variation (i j):ℤ)))
  (p - step 0 - step 1 - step 2,cost 0+cost 1+cost 2,inside 0 && inside 1 && inside 2)
def fold (p:Vec):Vec × ℕ × Bool:=foldIn (chart p) p
end OpenMath.A299896.BarData
namespace OpenMath.A299896.FastBarTable
open BarData
private def offsetsBlock0 (n:ℕ):ℕ:=
  match n % 8 with
  | 0=>0
  | 1=>0x443333555553335555522244444244424441333131302221
  | 2=>0x555666420206660042266642020531151135311424242333
  | 3=>0x555666420316661043266642020531252135311424242333
  | 4=>0x111000246460006624400024646135515531355242424333
  | 5=>0x111001246461006624400024646135515531355242424333
  | 6=>0x111010246460006624401024646135515531355242424333
  | _=>0x111000246460106624400124646135515531355242424333
private def offsetsBlock1 (n:ℕ):ℕ:=
  match n % 8 with
  | 0=>0x600533764642113011012111300465522112121453232433
  | 1=>0x653777531316661043246621100642252135121534242433
  | 2=>0x635777531316641021066643120642252115321534242433
  | 3=>0x655777531316661043266643120642252135321534242433
  | 4=>0x822766764645433011035411300665542114121554242433
  | 5=>0x822766764645533011035511300665542114121554242433
  | 6=>0x833777753536643021046621300664452115121554242433
  | _=>0x833777764646643021046621300665552115121554242433
private def offsetsBlock2 (n:ℕ):ℕ:=
  match n % 8 with
  | 0=>0x853777753536663043246621300664452135121554242433
  | 1=>0x835777753536643021066643320664452115321554242433
  | 2=>0x855777753536663043266643320664452135321554242433
  | 3=>0x511422677771006524301024635366615431354352424433
  | 4=>0x511422677771006624401024635366615531354352424433
  | 5=>0x511422677771006524301024646366615431355352424433
  | 6=>0x60112100133354476611210013211245562112324532343
  | _=>0x563666420317771153346620011531262245112425342343
private def offsetsBlock3 (n:ℕ):ℕ:=
  match n % 8 with
  | 0=>0x365466200117771153366642031511262245312425342343
  | 1=>0x565666420317771153366642031531262245312425342343
  | 2=>0x282345100136674476634510013411265564112425542343
  | 3=>0x282355100136674476635510013411265564112425542343
  | 4=>0x383466200137773375546620013511264465112425542343
  | 5=>0x583666420337773375546620013531264465112425542343
  | 6=>0x383466200137774476646620013511265565112425542343
  | _=>0x385466200137773375566642033511264465312425542343
private def offsetsBlock4 (n:ℕ):ℕ:=
  match n % 8 with
  | 0=>0x585666420337773375566642033531264465312425542343
  | 1=>0x151001235462247767700123546134536661345243524343
  | 2=>0x151001246462247767700123546135536661345243524343
  | 3=>0x151001235462247767700124646134536661355243524343
  | 4=>0x610534764753224122112111300465633222121454332443
  | 5=>0x160223211244355477611210013322346562112434532443
  | 6=>0x660534753664356376512210202464545462111454532443
  | _=>0x660534764774356376512211302465645462121454532443
private def offsetsBlock5 (n:ℕ):ℕ:=
  match n % 8 with
  | 0=>0x660534753664357477612210213464546562112454532443
  | 1=>0x662767531427672154335510000642363244111535342443
  | 2=>0x662767531427672154335511100642363244121535342443
  | 3=>0x663777531427772154346621100642363245121535342443
  | 4=>0x662767531427672154335510011642363244112535342443
  | 5=>0x663777531427772154346620011642363245112535342443
  | 6=>0x862767753647674154335510200664563244111555342443
  | _=>0x831756764755444122124301300665653223121555342443
private def offsetsBlock6 (n:ℕ):ℕ:=
  match n % 8 with
  | 0=>0x851756764755464144324301300665653243121555342443
  | 1=>0x861756764756574154324401300665663243121555342443
  | 2=>0x832766764755444122135411300665653224121555342443
  | 3=>0x862767753647674154335511300664563244121555342443
  | 4=>0x862767764757674154335511300665663244121555342443
  | 5=>0x863777753647774154346621300664563245121555342443
  | 6=>0x863777764757774154346621300665663245121555342443
  | _=>0x682767531447674376535510002642365464111535542443
private def offsetsBlock7 (n:ℕ):ℕ:=
  match n % 8 with
  | 0=>0x381445211246575477623400013522366563112535542443
  | 1=>0x581645431446575477623400013542366563112535542443
  | 2=>0x681756531446575477624400013642366563112535542443
  | 3=>0x682767531447674376535510013642365464112535542443
  | 4=>0x382445211246675477634510013522366564112535542443
  | 5=>0x682767531447675477635510013642366564112535542443
  | 6=>0x683777531447774376546620013642365465112535542443
  | _=>0x683777531447775477646620013642366565112535542443
private def offsetsBlock8 (n:ℕ):ℕ:=
  match n % 8 with
  | 0=>0x882767753667676376535510202664565464111555542443
  | 1=>0x871756764775466366524301302665655463121555542443
  | 2=>0x881756764776576376524401302665665463121555542443
  | 3=>0x882767764777676376535511302665665464121555542443
  | 4=>0x781645653666577477623400213564566563112555542443
  | 5=>0x881756753666577477624400213664566563112555542443
  | 6=>0x882767753667677477635510213664566564112555542443
  | _=>0x221112357572117735500024646246626641355353524443
private def offsetsBlock9 (n:ℕ):ℕ:=
  match n % 8 with
  | 0=>0x421312577772117735500024646266626641355353524443
  | 1=>0x521423677772117735501024646366626641355353524443
  | 2=>0x241112357572137757700024646246626661355353524443
  | 3=>0x441312577772137757700024646266626661355353524443
  | 4=>0x251112357573247767700124646246636661355353524443
  | 5=>0x536666431206640120177753131532151216422424253334
  | 6=>0x356466211006660142377753131512151236422424253334
  | _=>0x556666431206660142377753131532151236422424253334
private def offsetsBlock10 (n:ℕ):ℕ:=
  match n % 8 with
  | 0=>0x115010246350105623442267777135414533666242435334
  | 1=>0x115010246460105623442267777135514533666242435334
  | 2=>0x115010246350106624442267777135415533666242435334
  | 3=>0x115010246460106624442267777135515533666242435334
  | 4=>0x6121113001210310153376464212121214655323245334
  | 5=>0x338466213006640320177775353512151216644424255334
  | 6=>0x538666433206640320177775353532151216644424255334
  | _=>0x358466213006660342377775353512151236644424255334
private def offsetsBlock11 (n:ℕ):ℕ:=
  match n % 8 with
  | 0=>0x558666433206660342377775353532151236644424255334
  | 1=>0x228354113004530310176676464412141216655424255334
  | 2=>0x228355113005530310176676464412141216655424255334
  | 3=>0x338466213006640320177776464512151216655424255334
  | 4=>0x601543775642113011023222411466522113232453243434
  | 5=>0x626776542315530010077654231643241116432534253434
  | 6=>0x626776542315531011077654231643242116432534253434
  | _=>0x636777542316641021077754231643252116432534253434
private def offsetsBlock12 (n:ℕ):ℕ:=
  match n % 8 with
  | 0=>0x626776542315530110177654231643241216432534253434
  | 1=>0x636777542316640120177754231643251216432534253434
  | 2=>0x813765775644323001045422411666532115232554253434
  | 3=>0x823766775645433011045422411666542115232554253434
  | 4=>0x815765775644323001065444431666532115432554253434
  | 5=>0x816765764534422000076554431665431116432554253434
  | 6=>0x826776764535532010077654431665441116432554253434
  | _=>0x816765775644423001076554431666532116432554253434
private def offsetsBlock13 (n:ℕ):ℕ:=
  match n % 8 with
  | 0=>0x826776764535533011077654431665442116432554253434
  | 1=>0x826776775645433011076554431666542116432554253434
  | 2=>0x826776775645533011077654431666542116432554253434
  | 3=>0x836777764536643021077754431665452116432554253434
  | 4=>0x836777764646643021077754431665552116432554253434
  | 5=>0x836777775646643021077754431666552116432554253434
  | 6=>0x212121357570006624412135757246615532466352435434
  | _=>0x412321577770006624412135757266615532466352435434
private def offsetsBlock14 (n:ℕ):ℕ:=
  match n % 8 with
  | 0=>0x512432677771006624412135757366615532466352435434
  | 1=>0x214121357570006624432157777246615532666352435434
  | 2=>0x414321577770006624432157777266615532666352435434
  | 3=>0x514432677771006624432157777366615532666352435434
  | 4=>0x215121357570106624443267777246615533666352435434
  | 5=>0x106232224111210310154377564323221214665433245434
  | 6=>0x606543777642213201054376653466522114654453245434
  | _=>0x706654777643213211054376653566522114654453245434
private def offsetsBlock15 (n:ℕ):ℕ:=
  match n % 8 with
  | 0=>0x606543766532212310154377764465421214665453245434
  | 1=>0x628776544315530210077676453643241116654534255434
  | 2=>0x628776544315530310177676453643241216654534255434
  | 3=>0x638777544316640320177776453643251216654534255434
  | 4=>0x318454224113420300176577564523231216665534255434
  | 5=>0x518654444313420300176577564543231216665534255434
  | 6=>0x618765544314420300176577564643231216665534255434
  | _=>0x328454224114530310176677564523241216665534255434
private def offsetsBlock16 (n:ℕ):ℕ:=
  match n % 8 with
  | 0=>0x628776544315530310177677564643241216665534255434
  | 1=>0x638777544316640320177777564643251216665534255434
  | 2=>0x817765777644323201065466653666532115654554255434
  | 3=>0x818765766534422200076576653665431116654554255434
  | 4=>0x828776766535532210077676653665441116654554255434
  | 5=>0x818765777644423201076576653666532116654554255434
  | 6=>0x828776777645433211076576653666542116654554255434
  | _=>0x828776777645533211077676653666542116654554255434
private def offsetsBlock17 (n:ℕ):ℕ:=
  match n % 8 with
  | 0=>0x718654666533422300176577764565431216665554255434
  | 1=>0x818765766534422300176577764665431216665554255434
  | 2=>0x828776766535532310177677764665441216665554255434
  | 3=>0x61112100133454576722321124211245663223324543344
  | 4=>0x266355100006771253476753142411162346423425353344
  | 5=>0x266355111006771253476753142412162346423425353344
  | 6=>0x366466211007771253477753142512162346423425353344
  | _=>0x266355100116771253476753142411262346423425353344
private def offsetsBlock18 (n:ℕ):ℕ:=
  match n % 8 with
  | 0=>0x366466200117771253477753142511262346423425353344
  | 1=>0x183234000135674576744521124311265665223425553344
  | 2=>0x283345100136674576744521124411265665223425553344
  | 3=>0x185234000135674576764543144311265665423425553344
  | 4=>0x186244000025673475675653144311164566423425553344
  | 5=>0x286355100026773475676753144411164566423425553344
  | 6=>0x286355100136773475676753144411264566423425553344
  | _=>0x386466200137773475677753144511264566423425553344
private def offsetsBlock19 (n:ℕ):ℕ:=
  match n % 8 with
  | 0=>0x386466200137774476677753144511265566423425553344
  | 1=>0x186244000135674576775653144311265666423425553344
  | 2=>0x286345100136774576775653144411265666423425553344
  | 3=>0x286355100136774576776753144411265666423425553344
  | 4=>0x386466200137774576777753144511265666423425553344
  | 5=>0x122000246461217735511235757135526642466243535344
  | 6=>0x142000246461237757711235757135526662466243535344
  | _=>0x152001246462347767711235757135536662466243535344
private def offsetsBlock20 (n:ℕ):ℕ:=
  match n % 8 with
  | 0=>0x124000246461217735531257777135526642666243535344
  | 1=>0x144000246461237757731257777135526662666243535344
  | 2=>0x154001246462347767731257777135536662666243535344
  | 3=>0x125010246461217735542367777135526643666243535344
  | 4=>0x16121113002321421253476475212132324656324345344
  | 5=>0x66122002133454776753475366211245664645324545344
  | 6=>0x76123102134564776753475366211255664645324545344
  | _=>0x66122113023453675653476477212144564656324545344
private def offsetsBlock21 (n:ℕ):ℕ:=
  match n % 8 with
  | 0=>0x268355102006771453476775364411162346645425355344
  | 1=>0x268355113006771453476775364412162346645425355344
  | 2=>0x368466213007771453477775364512162346645425355344
  | 3=>0x138243013004541421275676475312152326656425355344
  | 4=>0x238354113004541421276676475412152326656425355344
  | 5=>0x158243013004561443475676475312152346656425355344
  | 6=>0x168244013005671453475676475312162346656425355344
  | _=>0x268355113006771453476776475412162346656425355344
private def offsetsBlock22 (n:ℕ):ℕ:=
  match n % 8 with
  | 0=>0x368466213007771453477776475512162346656425355344
  | 1=>0x187234002135674776764565366311265665645425555344
  | 2=>0x188244002025673675675675366311164566645425555344
  | 3=>0x288355102026773675676775366411164566645425555344
  | 4=>0x188244002135674776775675366311265666645425555344
  | 5=>0x288345102136774776775675366411265666645425555344
  | 6=>0x288355102136774776776775366411265666645425555344
  | _=>0x178243013024563665675676477312154566656425555344
private def offsetsBlock23 (n:ℕ):ℕ:=
  match n % 8 with
  | 0=>0x188244013025673675675676477312164566656425555344
  | 1=>0x288355113026773675676776477412164566656425555344
  | 2=>0x600533786862115213212113522477724322243463333544
  | 3=>0x620533786882117435412113524477726542243463533544
  | 4=>0x620533786882117535512113524477726642243463533544
  | 5=>0x602533788862115413212135744477724322465463335544
  | 6=>0x602533788862115413212135755477724322466463335544
  | _=>0x60112122353356678811212235223447772234334633454
private def offsetsBlock24 (n:ℕ):ℕ:=
  match n % 8 with
  | 0=>0x260112344573358678811212435245647772234354633454
  | 1=>0x260112355573358678811212435246647772234354633454
  | 2=>0x62112124353356878811234457223447772456334635454
  | 3=>0x62112124353356878811235557223447772466334635454
  | 4=>0x720645875864335233213212411576744332232464433554
  | 5=>0x610534786863225223212113522477734332243464433554
  | 6=>0x720645886864335233213213522577744332243464433554
  | _=>0x270334322355466588712311124433457672223444633554
private def offsetsBlock25 (n:ℕ):ℕ:=
  match n % 8 with
  | 0=>0x160223222354356678811212235333447772234444633554
  | 1=>0x270334322355466688812312235433457772234444633554
  | 2=>0x740645875884337455413212413576746552232464633554
  | 3=>0x760645875884357477613212413576746572232464633554
  | 4=>0x770645875885467487613312413576756572232464633554
  | 5=>0x470334544575468588712311324455657672223464633554
  | 6=>0x670534764775468588712311324475657672223464633554
  | _=>0x770645864775468588713311324575657672223464633554
private def offsetsBlock26 (n:ℕ):ℕ:=
  match n % 8 with
  | 0=>0x660534775884358578712212424476747672233464633554
  | 1=>0x760645875884358578713212424576747672233464633554
  | 2=>0x670534775885468588712312424476757672233464633554
  | 3=>0x630534786883227445412113524477736552243464633554
  | 4=>0x740645886884337455413213524577746552243464633554
  | 5=>0x360223444574358678811212435355647772234464633554
  | 6=>0x470334544575468688812312435455657772234464633554
  | _=>0x530423686883228646611113535377737752244464633554
private def offsetsBlock27 (n:ℕ):ℕ:=
  match n % 8 with
  | 0=>0x630534786883228646612113535477737752244464633554
  | 1=>0x350223466683248668811113535357737772244464633554
  | 2=>0x550423686883248668811113535377737772244464633554
  | 3=>0x360223466684358678811213535357747772244464633554
  | 4=>0x660534786884358678812213535477747772244464633554
  | 5=>0x760645886884358678813213535577747772244464633554
  | 6=>0x670534786885468688812313535477757772244464633554
  | _=>0x6121135221212512353378686224323424777333346445
private def offsetsBlock28 (n:ℕ):ℕ:=
  match n % 8 with
  | 0=>0x206121357441214512353378886246523424777353346445
  | 1=>0x206121357551214512353378886246623424777353346445
  | 2=>0x26121135241214734553378688224325644777333546445
  | 3=>0x26121135241215735553378688224326644777333546445
  | 4=>0x601543786862115213223223522477724323343463344545
  | 5=>0x702654886753214112134333522577623224343463344545
  | 6=>0x702654886863215213234333522577724324343463344545
  | _=>0x207343335222311411265488675434322325776443346545
private def offsetsBlock29 (n:ℕ):ℕ:=
  match n % 8 with
  | 0=>0x106232235221212512354378686334323424777443346545
  | 1=>0x207343335222312512365488686434323425777443346545
  | 2=>0x603543788862115413223245744477724323565463346545
  | 3=>0x704654888753214312134355744577623224565463346545
  | 4=>0x704654888863215413234355744577724324565463346545
  | 5=>0x706654888753214312154377764577623224765463346545
  | 6=>0x707654888753314312165487764577623225765463346545
  | _=>0x606543788752214412254378875477623324776463346545
private def offsetsBlock30 (n:ℕ):ℕ:=
  match n % 8 with
  | 0=>0x706654888753214412254378875577623324776463346545
  | 1=>0x706654888863215413254378875577724324776463346545
  | 2=>0x407343557442313411265488875456522325776463346545
  | 3=>0x607543777642313411265488875476522325776463346545
  | 4=>0x707654877643313411265488875576522325776463346545
  | 5=>0x607543788752314412265488875477623325776463346545
  | 6=>0x503432688861115513323246866377724423577463346545
  | _=>0x603543788862115513323246866477724423577463346545
private def offsetsBlock31 (n:ℕ):ℕ:=
  match n % 8 with
  | 0=>0x305232468661115513343268886357724423777463346545
  | 1=>0x505432688861115513343268886377724423777463346545
  | 2=>0x306232457441214512354378886356523424777463346545
  | 3=>0x306232468661215513354378886357724424777463346545
  | 4=>0x606543788862215513354378886477724424777463346545
  | 5=>0x407343557442314512365488886456523425777463346545
  | 6=>0x607543788862315513365488886477724425777463346545
  | _=>0x61112122353456678822322235223447773334334644455
private def offsetsBlock32 (n:ℕ):ℕ:=
  match n % 8 with
  | 0=>0x72123111244565687833432235222356774334334644455
  | 1=>0x72123122354566688833432235223457774334334644455
  | 2=>0x27132124113432532364587586223243435767334446455
  | 3=>0x16121135222322522353478686224333434777334446455
  | 4=>0x27132135223432532364588686224343435777334446455
  | 5=>0x63112124353456878822344457223447773556334646455
  | 6=>0x74123113244565887833454457222356774556334646455
  | _=>0x74123124354566888833454457223457774556334646455
private def offsetsBlock33 (n:ℕ):ℕ:=
  match n % 8 with
  | 0=>0x76123113244565887853476477222356774756334646455
  | 1=>0x77133113244565887864586477222356775756334646455
  | 2=>0x66122124243455877853477588223346774767334646455
  | 3=>0x76123124244565887853477588223356774767334646455
  | 4=>0x76123124354566888853477588223457774767334646455
  | 5=>0x47132124133434754564587588223245655767334646455
  | 6=>0x67132124133454776764587588223245675767334646455
  | _=>0x77133124134564786764587588223255675767334646455
private def offsetsBlock34 (n:ℕ):ℕ:=
  match n % 8 with
  | 0=>0x67132124243455877864587588223346775767334646455
  | 1=>0x53111135352346868822346668224437773577334646455
  | 2=>0x63112135353456878822346668224447773577334646455
  | 3=>0x35111135352326846642368688224437753777334646455
  | 4=>0x55111135352346868842368688224437773777334646455
  | 5=>0x36121135242324744553478688224335654777334646455
  | 6=>0x36121135352326846653478688224437754777334646455
  | _=>0x66122135353456878853478688224447774777334646455
private def offsetsBlock35 (n:ℕ):ℕ:=
  match n % 8 with
  | 0=>0x47132135243434754564588688224345655777334646455
  | 1=>0x67132135353456878864588688224447775777334646455
  | 2=>0
  | 3=>0
  | 4=>0
  | 5=>0
  | 6=>0
  | _=>0
def offsetsTree8_0 (n:ℕ):ℕ:=
  match (n / 8) % 8 with
  | 0=>offsetsBlock0 n
  | 1=>offsetsBlock1 n
  | 2=>offsetsBlock2 n
  | 3=>offsetsBlock3 n
  | 4=>offsetsBlock4 n
  | 5=>offsetsBlock5 n
  | 6=>offsetsBlock6 n
  | _=>offsetsBlock7 n
def offsetsTree8_1 (n:ℕ):ℕ:=
  match (n / 8) % 8 with
  | 0=>offsetsBlock8 n
  | 1=>offsetsBlock9 n
  | 2=>offsetsBlock10 n
  | 3=>offsetsBlock11 n
  | 4=>offsetsBlock12 n
  | 5=>offsetsBlock13 n
  | 6=>offsetsBlock14 n
  | _=>offsetsBlock15 n
def offsetsTree8_2 (n:ℕ):ℕ:=
  match (n / 8) % 8 with
  | 0=>offsetsBlock16 n
  | 1=>offsetsBlock17 n
  | 2=>offsetsBlock18 n
  | 3=>offsetsBlock19 n
  | 4=>offsetsBlock20 n
  | 5=>offsetsBlock21 n
  | 6=>offsetsBlock22 n
  | _=>offsetsBlock23 n
def offsetsTree8_3 (n:ℕ):ℕ:=
  match (n / 8) % 8 with
  | 0=>offsetsBlock24 n
  | 1=>offsetsBlock25 n
  | 2=>offsetsBlock26 n
  | 3=>offsetsBlock27 n
  | 4=>offsetsBlock28 n
  | 5=>offsetsBlock29 n
  | 6=>offsetsBlock30 n
  | _=>offsetsBlock31 n
def offsetsTree8_4 (n:ℕ):ℕ:=
  match (n / 8) % 8 with
  | 0=>offsetsBlock32 n
  | 1=>offsetsBlock33 n
  | 2=>offsetsBlock34 n
  | 3=>offsetsBlock35 n
  | 4=>0
  | 5=>0
  | 6=>0
  | _=>0
def offsets (n:ℕ):ℕ:=
  match (n / 64) % 8 with
  | 0=>offsetsTree8_0 n
  | 1=>offsetsTree8_1 n
  | 2=>offsetsTree8_2 n
  | 3=>offsetsTree8_3 n
  | 4=>offsetsTree8_4 n
  | 5=>0
  | 6=>0
  | _=>0
private def anchorRowsBlock0 (n:ℕ):ℕ:=
  match n % 8 with
  | 0=>0
  | 1=>0
  | 2=>0
  | 3=>0
  | 4=>0
  | 5=>0
  | 6=>0x102bf0000000000000000000000000000000000000000000000000000000400dc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | _=>0
private def anchorRowsBlock2 (n:ℕ):ℕ:=
  match n % 8 with
  | 0=>0
  | 1=>0
  | 2=>0
  | 3=>0
  | 4=>0x3fa5400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 5=>0
  | 6=>0
  | _=>0
private def anchorRowsBlock9 (n:ℕ):ℕ:=
  match n % 8 with
  | 0=>0xfabf0000000000000000000000000000000000000000000000000000000000000000f837000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 1=>0x39afc000000000000000000000000000000000000000000000000001c86e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 2=>0
  | 3=>0
  | 4=>0
  | 5=>0
  | 6=>0
  | _=>0
private def anchorRowsBlock10 (n:ℕ):ℕ:=
  match n % 8 with
  | 0=>0
  | 1=>0
  | 2=>0
  | 3=>0
  | 4=>0
  | 5=>0
  | 6=>0x1c52a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | _=>0
private def anchorRowsBlock11 (n:ℕ):ℕ:=
  match n % 8 with
  | 0=>0xf695000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 1=>0
  | 2=>0
  | 3=>0
  | 4=>0
  | 5=>0
  | 6=>0
  | _=>0
private def anchorRowsBlock13 (n:ℕ):ℕ:=
  match n % 8 with
  | 0=>0
  | 1=>0
  | 2=>0x38afc0000cebf00000000000000000000000000000000000000330dc0000e037000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 3=>0xcebf0000000000000000000000000000000000000000001986e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 4=>0xcebf00000000000000000000000000000000000000000000000cc37000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 5=>0
  | 6=>0
  | _=>0
private def anchorRowsBlock14 (n:ℕ):ℕ:=
  match n % 8 with
  | 0=>0
  | 1=>0
  | 2=>0
  | 3=>0
  | 4=>0
  | 5=>0
  | 6=>0x32a55952aca95000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | _=>0
private def anchorRowsBlock15 (n:ℕ):ℕ:=
  match n % 8 with
  | 0=>0xde95000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 1=>0
  | 2=>0
  | 3=>0
  | 4=>0
  | 5=>0
  | 6=>0
  | _=>0
private def anchorRowsBlock17 (n:ℕ):ℕ:=
  match n % 8 with
  | 0=>0
  | 1=>0
  | 2=>0x2eb1c000000000000000000000b83900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 3=>0x1a97e000000000000000000000000000000000000000000000000000d237000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 4=>0x1a97ecabf605f8000000000000000000000000000000000000017c6ec837691b80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 5=>0x605f8000000000000000000000000000000000000000000be37000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 6=>0
  | _=>0
private def anchorRowsBlock18 (n:ℕ):ℕ:=
  match n % 8 with
  | 0=>0x2ec00000000000000000000000a01a0000000000000000000002e074000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 1=>0
  | 2=>0
  | 3=>0
  | 4=>0
  | 5=>0
  | 6=>0xb8930000000000000000000002e07c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | _=>0x1792abc95000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def anchorRowsBlock19 (n:ℕ):ℕ:=
  match n % 8 with
  | 0=>0xc695000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 1=>0xd095684a80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 2=>0
  | 3=>0
  | 4=>0
  | 5=>0
  | 6=>0
  | _=>0
private def anchorRowsBlock21 (n:ℕ):ℕ:=
  match n % 8 with
  | 0=>0
  | 1=>0
  | 2=>0
  | 3=>0
  | 4=>0xc6bf000000001558e000000000000000000000541d000000000c437000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 5=>0xc6bf5e5facafc0000000000000000000000000000000001606eba37621b80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 6=>0xc6bf5e5facafc00000000000000000000000000000000000000b0375d1bb10dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | _=>0x2cafc000000000000000000000000000000000000000000581b80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def anchorRowsBlock22 (n:ℕ):ℕ:=
  match n % 8 with
  | 0=>0
  | 1=>0x156000000000000000000000000000000000000000000002a074000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 2=>0
  | 3=>0
  | 4=>0
  | 5=>0
  | 6=>0
  | _=>0x544c800000000000000002a07c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def anchorRowsBlock23 (n:ℕ):ℕ:=
  match n % 8 with
  | 0=>0x15d2aae95574a80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 1=>0xb8955c4a80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 2=>0xc295614ab0a54000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 3=>0
  | 4=>0
  | 5=>0
  | 6=>0
  | _=>0
private def anchorRowsBlock24 (n:ℕ):ℕ:=
  match n % 8 with
  | 0=>0
  | 1=>0
  | 2=>0
  | 3=>0
  | 4=>0
  | 5=>0
  | 6=>0x102c000000000000000000000000000000000000000000000000000000004010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | _=>0
private def anchorRowsBlock25 (n:ℕ):ℕ:=
  match n % 8 with
  | 0=>0xfac00000000000000000000000000000000000000000000000000000000000000000f840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 1=>0
  | 2=>0x2eb34000000000000000000000b84400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 3=>0
  | 4=>0
  | 5=>0x9ec7000000000000000004e1c8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 6=>0x2bafc00009ac9000000000000000000000260f40000ac37000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | _=>0x2bafd497e9abf00000000000000000000000001306ea237561b80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def anchorRowsBlock26 (n:ℕ):ℕ:=
  match n % 8 with
  | 0=>0xfac20000000000000000000002bafd497e9abf0000000000000883800000000000009837511bab0dc000000000000000000000f82900000000000000000000000000000000000000000000000000000000000000000000
  | 1=>0x9abf00000000000000000000000000000000004c1b80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 2=>0x102c20000000000000000000000000000009b0100000000000000000420d00000000000000000260f800000000000000000000000000000400a400000000000000000000000000000000000000000000000000000000000
  | 3=>0x9f0000000000000000000420d2106800000000000000001383a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 4=>0x2ec1800000000000000000000088910000000000000881c0000000000000000000002e05c0000000000000000000000000000000000000000000000000000000000000000000000000000
  | 5=>0
  | 6=>0
  | _=>0
private def anchorRowsBlock27 (n:ℕ):ℕ:=
  match n % 8 with
  | 0=>0x4e49a62692d3696954b4b2607d383e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 1=>0xa095504a80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 2=>0xb8b10000000000000aa95554aaaa540000000000002e0600000000000000000000000000000000000000000000000000000000000000000000000000000
  | 3=>0
  | 4=>0x31a300000000000000000000000000000000000000000000000000000000000000000000000000000
  | 5=>0
  | 6=>0
  | _=>0
private def anchorRowsBlock28 (n:ℕ):ℕ:=
  match n % 8 with
  | 0=>0x3facc0000f6b3000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 1=>0
  | 2=>0
  | 3=>0
  | 4=>0
  | 5=>0
  | 6=>0
  | _=>0
private def anchorRowsBlock29 (n:ℕ):ℕ:=
  match n % 8 with
  | 0=>0
  | 1=>0x39b00000000000000000000000000000000000000000000000000001c8800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 2=>0x38b000000cec000000000000000000000000000000000000000331000000e040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 3=>0x1a980000000000000000000000000000000000000000000000000000d240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 4=>0xc6c0000000001559a0000000000000000000005422800000000c440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 5=>0x9ecd000000000000000004e220000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 6=>0
  | _=>0x1417e0000476380000000000000000230e800009e37000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def anchorRowsBlock30 (n:ℕ):ℕ:=
  match n % 8 with
  | 0=>0x1417e96bf466421b1c000000000000210e5146e94374f1b80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 1=>0x1417e96bf465f800000000000000000000000008a374a1ba78dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 2=>0x38b09a984c6c2000000001417e96bf465f80000000000003c1c0000000000000451ba50dd3c6e00000000310a5a452e02900000000000000000000000000000000000000000000000000000000000000000000
  | 3=>0x39b080000000000000000000000000467f8000000000000000000000000000000000228ec000000000000000000000000072148000000000000000000000000000000000000000000000000000000000000000
  | 4=>0xcec200000000000000000478021c000000000000001d86800000000000021075183a00000000000000000cc2900000000000000000000000000000000000000000000000000000000000000000000
  | 5=>0x1560c9f06000000000000000003c48800000000781c000000000000000004e0baa05c0000000000000000000000000000000000000000000000000000000000000000000000000000
  | 6=>0
  | _=>0
private def anchorRowsBlock31 (n:ℕ):ℕ:=
  match n % 8 with
  | 0=>0x2124c0000000000002107c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 1=>0x2326515288895444aa225d183e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 2=>0x4e588000000009295494aa4a54000000004e0c000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 3=>0x545a0000000009c954e4aa7255392a000000002a0600000000000000000000000000000000000000000000000000000000000000000000000000000
  | 4=>0x55462ba3c0000000000000000000000000000000000000000000000000000000000000000000000000000
  | 5=>0
  | 6=>0x32acc0000c2b3000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | _=>0xd0b3000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def anchorRowsBlock32 (n:ℕ):ℕ:=
  match n % 8 with
  | 0=>0x1c566deb3000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 1=>0
  | 2=>0
  | 3=>0
  | 4=>0
  | 5=>0
  | 6=>0
  | _=>0
private def anchorRowsBlock33 (n:ℕ):ℕ:=
  match n % 8 with
  | 0=>0
  | 1=>0
  | 2=>0
  | 3=>0xcec0000000000000000000000000000000000000000000198800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 4=>0x1a980cac060600000000000000000000000000000000000000017c80c840692000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 5=>0xc6c05e602cb0000000000000000000000000000000000016080ba40622000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 6=>0x2bb0000009ad6000000000000000000000261180000ac40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | _=>0x1418000004766800000000000000002311400009e40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def anchorRowsBlock34 (n:ℕ):ℕ:=
  match n % 8 with
  | 0=>0x92c0000020b340000000000002011000009040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 1=>0x92bf445f9fb2400000000000000000f87a8637481b80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 2=>0x92bf445f9fafced8e0000000000000e8747c37431ba40dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 3=>0x1a984c6c2000000000000092bf445f9fafc00000000361c1b0e0000000003e1ba18dd206e00000000000018852d22900000000000000000000000000000000000000000000000000000000000000000000
  | 4=>0xcac25e612bb09418492c2445f9fafc0000000000001a0f00000000000001f0dd0c6e90374f14ab0a57452c82900000000000000000000000000000000000000000000000000000000000000000000
  | 5=>0xcec260612cb080000000000001fc04ee00000000001a068d034000000001d074f87c00000000000016052be2966148000000000000000000000000000000000000000000000000000000000000000
  | 6=>0x9b07478320c180000000036489a248d034681e360e000000000801d460ba60b40000000000000000000000000000000000000000000000000000000000000000000000000000
  | _=>0x1b24400000000360e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def anchorRowsBlock35 (n:ℕ):ℕ:=
  match n % 8 with
  | 0=>0
  | 1=>0xe932000000001d07c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 2=>0x202c4f9347a9b3d4a9ea58f83e801f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 3=>0x232d000008495424aa1255092a0000460c000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 4=>0x262d400008eb3474aa3a551d2a8e954947a60600000000000000000000000000000000000000000000000000000000000000000000000000000
  | 5=>0x9cb3000000000000000000000282300000000000000000000000000000000000000000000000000000000000000000000000000000
  | 6=>0x15d66aab3000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | _=>0x17966b8b3000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def anchorRowsBlock36 (n:ℕ):ℕ:=
  match n % 8 with
  | 0=>0x19566c6b3615980000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 1=>0x685980000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 2=>0
  | 3=>0
  | 4=>0
  | 5=>0
  | 6=>0
  | _=>0
private def anchorRowsBlock37 (n:ℕ):ℕ:=
  match n % 8 with
  | 0=>0
  | 1=>0
  | 2=>0
  | 3=>0
  | 4=>0xcec000000000000000000000000000000000000000000000000cc40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 5=>0x60600000000000000000000000000000000000000000000be40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 6=>0xc6c05e602cb0000000000000000000000000000000000000000b0405d2031100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | _=>0x2bb0149809ac0000000000000000000000000013080a240562000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def anchorRowsBlock38 (n:ℕ):ℕ:=
  match n % 8 with
  | 0=>0x1418096c0466aa1b3400000000000021111148094404f2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 1=>0x92c044601fb5800000000000000000f88c8640482000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 2=>0x1eb00e59a0000000000000e08a7840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 3=>0x1eafce1906ac7000000000d0726e373c1b80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 4=>0xc6c20000000000000000000001eafce17e66c90000000000000643d371b9e0dc000000000000000000000c42900000000000000000000000000000000000000000000000000000000000000000000
  | 5=>0x5e612bb09418492c200001eafce17e66bf0000170e0b8700000321b9b8dcf06e00004814a78a55852ba2900000000000000000000000000000000000000000000000000000000000000000000
  | 6=>0xcec260612cb09498496c244611eb08e1fe6701000000000b43400000000190f8dc7678374314a50a54452b0295f14b30a400000000000000000000000000000000000000000000000000000000000
  | _=>0x9ac246829fc1ce60c6b00000017244b4345a1b2e0e00000d03a701d3e16a28b13052000000000000000000000000000000000000000000000000000000000000000000000000
private def anchorRowsBlock39 (n:ℕ):ℕ:=
  match n % 8 with
  | 0=>0x21c1800000000000000000b92200002e0e000000000000000002105c0000000000000000000000000000000000000000000000000000000000000000000000000000
  | 1=>0
  | 2=>0xd126649a314d9907cd03e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 3=>0xe1686e94364a9b254d92e701f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 4=>0x212c4f96a76b63b4a9da54ed2a76963e0c210600000000000000000000000000000000000000000000000000000000000000000000000000000
  | 5=>0x1156484b3000000000000000004246222400000000000000000000000000000000000000000000000000000000000000000000000000000
  | 6=>0x12d6c92b347598000000000000000024a300000000000000000000000000000000000000000000000000000000000000000000000000000
  | _=>0xa0b34e5980000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def anchorRowsBlock40 (n:ℕ):ℕ:=
  match n % 8 with
  | 0=>0xaeb3555980000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 1=>0xbcb35c5980000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 2=>0xcab3000030acc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 3=>0
  | 4=>0
  | 5=>0
  | 6=>0
  | _=>0
private def anchorRowsBlock41 (n:ℕ):ℕ:=
  match n % 8 with
  | 0=>0
  | 1=>0
  | 2=>0
  | 3=>0
  | 4=>0
  | 5=>0
  | 6=>0
  | _=>0x2cb00000000000000000000000000000000000000000000582000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def anchorRowsBlock42 (n:ℕ):ℕ:=
  match n % 8 with
  | 0=>0xfc210000000000000000000002bb0149809ac000000000000008ace0000000000000984051202b100000000000000000000000f82e00000000000000000000000000000000000000000000000000000000000000000000
  | 1=>0x1418096c04660000000000000000000000000008a404a2027900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 2=>0x92c044601fb00ed9a0000000000000e88a7c40432024100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 3=>0x1eb00e1aa6acd000000000d0886e403c2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 4=>0xd98062d600000000000006046352000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 5=>0xd97e62bf2d63800000000583a301b9a8dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 6=>0x2bb09418492c2000000000d97e62bf2c6414b1ca07050392b1b980dcd46e00000000240a53c52ac2900000000000000000000000000000000000000000000000000000000000000000000
  | _=>0x2cb09498496c244611eb08d98462bf2c7f8000098784c3c0000158ecc06e6a373c14a18a52852a22958148000000000000000000000000000000000000000000000000000000000000000
private def anchorRowsBlock43 (n:ℕ):ℕ:=
  match n % 8 with
  | 0=>0x9ac246611fb08e20a63072d8014c0099244c1a260f14074b03a603e37161f0a51452982900000000000000000000000000000000000000000000000000000000000000000000
  | 1=>0xee0c6b06000000000a1224c92260f1407000000000340b9d05c0000000000000000000000000000000000000000000000000000000000000000000000000000
  | 2=>0x509300001407c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 3=>0x58992b4a15260b03e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 4=>0x8b08000000000d16260b52f4d97a54bd2c601f340c000000000881900000000000000000000000000000000000000000000000000000000000000000000
  | 5=>0xe9686eb234599a254d12a689536481d0600000000000000000000000000000000000000000000000000000000000000000000000000000
  | 6=>0x7ab63b5980000000000003b461ea3c0000000000000000000000000000000000000000000000000000000000000000000000000000
  | _=>0x88b3425980000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def anchorRowsBlock44 (n:ℕ):ℕ:=
  match n % 8 with
  | 0=>0x96b34959a3acc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 1=>0x5059a72cc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 2=>0x5759aaacc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 3=>0
  | 4=>0x31a3000000000000000000000000000000000000000000000000000000000000
  | 5=>0
  | 6=>0
  | _=>0
private def anchorRowsBlock46 (n:ℕ):ℕ:=
  match n % 8 with
  | 0=>0
  | 1=>0x9ac100000000000000000000000000000000004c2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 2=>0x39085ac42c821000000001418096c0466000000000000003d6700000000000004520251013c8000000000310b9a45ce02e00000000000000000000000000000000000000000000000000000000000000000000
  | 3=>0x1ac42c821000000000000092c044601fb000000000037671bb38000000003e202190120800000000000001885cd22e00000000000000000000000000000000000000000000000000000000000000000000
  | 4=>0xc8210000000000000000000001eb00e18066d60000000000000644637201e100000000000000000000000c42e00000000000000000000000000000000000000000000000000000000000000000000
  | 5=>0xd98062c02d66800000000584530201a900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 6=>0x5ec02a6a93b3400004c44292017100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | _=>0x1418492c200000000000005ebf2a5f92b2400000000241e948dcb86e000000000000120529e2900000000000000000000000000000000000000000000000000000000000000000000
private def anchorRowsBlock47 (n:ℕ):ℕ:=
  match n % 8 with
  | 0=>0x96c244611eb08d9845ec22a5f92afc884a4038201d120dca46e5c3735149e0a50c52942900000000000000000000000000000000000000000000000000000000000000000000
  | 1=>0x9ac246611fb08e18462c22a8292c0489163e1a1f0d90074907c523b30149b8a4f8528a294c148000000000000000000000000000000000000000000000000000000000000000
  | 2=>0x67072d8313c18000040911f0d9007000004c1d2c0b990b40000000000000000000000000000000000000000000000000000000000000000000000000000
  | 3=>0x204c9007c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 4=>0x37840000000004cb1244d11a6c903e4c1f000000000d832000000000000000000000000000000000000000000000000000000000000000000000000
  | 5=>0x3d841bc20000058b4295914254a12a50972c0c00000d832781900000000000000000000000000000000000000000000000000000000000000000000
  | 6=>0x64b52f5b16accb52a5a952f47990600000000000000000000000000000000000000000000000000000000000000000000000000000
  | _=>0x36599a2cc0000000000001b2300000000000000000000000000000000000000000000000000000000000000000000000000000
private def anchorRowsBlock48 (n:ℕ):ℕ:=
  match n % 8 with
  | 0=>0x3d599dacc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 1=>0x4459a12cc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 2=>0x4b59a4acd1d6600000000000000000928c00000000000000000000000000000000000000000000000000000000000000000000
  | 3=>0x1396600000000000000000000050460000000000000000000000000000000000000000000000000000000000000000
  | 4=>0x55462ba3000000000000000000000000000000000000000000000000000000000000
  | 5=>0
  | 6=>0
  | _=>0
private def anchorRowsBlock50 (n:ℕ):ℕ:=
  match n % 8 with
  | 0=>0x2eb64000000000000000000000a2d00000000000000000000002e104000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 1=>0x155b20000000000000000000000000000000000000000002a108000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 2=>0x104210000000000000000000000000000009adb000000000000000004368000000000000000002610c00000000000000000000000000000400b800000000000000000000000000000000000000000000000000000000000
  | 3=>0x3a08400000000000000000000000004660800000000000000000000000000000000022900000000000000000000000000072170000000000000000000000000000000000000000000000000000000000000000
  | 4=>0xcc215f10ac0854442942144601fb040000000000001ab480000000000001f1010c8090404f172b0b9745cc82e00000000000000000000000000000000000000000000000000000000000000000000
  | 5=>0x5f10ac0854442942100001eb00e18066c1000017b38bd9c000032201b900f08000004817278b9585cba2e00000000000000000000000000000000000000000000000000000000000000000000
  | 6=>0x2c08544429421000000000d98062c02c6a94b38a59c52ce2b2018100d48000000000240b93c5cac2e00000000000000000000000000000000000000000000000000000000000000000000
  | _=>0x14442942100000000000005ec02a6012b5800000000242314900b8800000000000001205c9e2e00000000000000000000000000000000000000000000000000000000000000000000
private def anchorRowsBlock51 (n:ℕ):ℕ:=
  match n % 8 with
  | 0=>0x942100000000000000000000011b007d9a00001e2291100000000000000000000000902e00000000000000000000000000000000000000000000000000000000000000000000
  | 1=>0x44611eb08d9845ec2000011afc799036c71a1c8e8dc886e00002e149a8a4f052862900000000000000000000000000000000000000000000000000000000000000000000
  | 2=>0x2e44552249ac346619fb08e18462c22a6111b0879fe3616181e0c0fc747644372914980a4dc527c294515260ad5012b809000000000000000000000000000000000000000000000000000
  | 3=>0x66c22c8292c1c7e0c370018490c078683a3c1d2416958b0c852000000000000000000000000000000000000000000000000000000000000000000000000
  | 4=>0x14c20000000001a498c270683e00000000140640000000000000000000000000000000000000000000000000000000000000000000000000000
  | 5=>0x17c20a61000001e5a0ea5071303c1f000014064b832000000000000000000000000000000000000000000000000000000000000000000000000
  | 6=>0x1ac20be105308245a90ad8852a4296240c14064b832681900000000000000000000000000000000000000000000000000000000000000000000
  | _=>0x428500000000000002b59142cc000000002846152400000000000002100800000000000000000000000000000000000000000000000000000000000
private def anchorRowsBlock52 (n:ℕ):ℕ:=
  match n % 8 with
  | 0=>0xa10a00000000000000000315b17accb5660000000017a30000000000000000000000a002000000000000000000000000000000000000000000000000000
  | 1=>0x1b2ccd1660000000000000d918000000000000000000000000000000000000000000000000000000000000000000000000
  | 2=>0x1eacced660000000000000ed187a8c00000000000000000000000000000000000000000000000000000000000000000000
  | 3=>0x222cd096600000000000000000848c44468000000000000000000000000000000000000000000000000000000000000000
  | 4=>0x25ae400008eb300000000000008ea8494625a3800000000000000000000000000000000000000000000000000000000000
  | 5=>0x29ae000000000000000000000000000000000014c9c0000000000000000000000000000000000000000000000000000000
  | 6=>0x2dadc00000000555400000000000005554000000000b64e000000000000000000000000000000000000000000000000000
  | _=>0
private def anchorRowsBlock53 (n:ℕ):ℕ:=
  match n % 8 with
  | 0=>0x31aa000000000000031aa000000000000000000000000000000000000000000000000000000000000
  | 1=>0
  | 2=>0
  | 3=>0
  | 4=>0
  | 5=>0
  | 6=>0
  | _=>0
private def anchorRowsBlock54 (n:ℕ):ℕ:=
  match n % 8 with
  | 0=>0
  | 1=>0
  | 2=>0
  | 3=>0x9ed900000000000000000436821b4000000000000000001388200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 4=>0xd02100000000000000000476ca1b640000000000001e34000000000000021105188400000000000000000cc2e00000000000000000000000000000000000000000000000000000000000000000000
  | 5=>0xd0216110ad0840000000000001fb6cedb2000000001ab40d5a0000000001d108f8860000000000001605cbe2e66170000000000000000000000000000000000000000000000000000000000000000
  | 6=>0xd0216110ad0854c42982145109f088e18266db000000000b9a0000000001910cdc8078404317250b9445cb02e5f17330b800000000000000000000000000000000000000000000000000000000000
  | _=>0x2d0854c42982145109f084dc4262c12c60800009da44ed2000015900c0806a403c17218b9285ca22e58170000000000000000000000000000000000000000000000000000000000000000
private def anchorRowsBlock55 (n:ℕ):ℕ:=
  match n % 8 with
  | 0=>0x982145109f084dc4260212a6012b04859c42ce221412100a4805c4035171e0b90c5c942e00000000000000000000000000000000000000000000000000000000000000000000
  | 1=>0x45109f084dc426021000011b0079aa36ce1b670e900888000002e171a8b8f05c862e00000000000000000000000000000000000000000000000000000000000000000000
  | 2=>0x1f084dc42602100000000071802ed600000b1186c8000000000170b8d45c782e00000000000000000000000000000000000000000000000000000000000000000000
  | 3=>0x9d1146891fb0ce18662c22a6111b0871842ebf1412890e8586e36372214948a4c0526e2a3e15a302538120000000000000000000000000000000000000000000000000000000
  | 4=>0x21444ea2466c32c6192b087a0a2f0714458886c483a2c3e1d16120a4ac54642b3a04a102400000000000000000000000000000000000000000000000000000000000
  | 5=>0x86103708000009264483e00001a0c900640000000000000000000000000000000000000000000000000000000000000000000000000000
  | 6=>0x9e1043081b840b2d455362c1f1a0c900649832000000000000000000000000000000000000000000000000000000000000000000000000
  | _=>0x1a428b6164f0822528eac8696634951c481006498325a0234010000000000000000000000000000000000000000000000000000000000000000
private def anchorRowsBlock56 (n:ℕ):ℕ:=
  match n % 8 with
  | 0=>0x42851dc28d2140000000011ad885660000214611a3c0000000034011d80908040000000000000000000000000000000000000000000000000000000
  | 1=>0x21428000000000000152cca1660000000014230a91a000000000000108040000000000000000000000000000000000000000000000000000000
  | 2=>0x18ae4bd665ab3000016aa0bd18628e00000000000000000000000000000000000000000000000000000000000000000000
  | 3=>0x1cae0d96668b3000000000d1506c8d39270000000000000000000000000000000000000000000000000000000000000000
  | 4=>0x20adcf57276b33b5400000ed5076a83d472093800000000000000000000000000000000000000000000000000000000000
  | 5=>0x115700000425400000000084a800002293800000000000000000000000000000000000000000000000000000000000
  | 6=>0x1356e0000495424aa0000092a8495400001349c0000000000000000000000000000000000000000000000000000000
  | _=>0x282a00000000050540000000000000000000000000000000000000000000000000000000000000000
private def anchorRowsBlock57 (n:ℕ):ℕ:=
  match n % 8 with
  | 0=>0x2baa00000000000002baa000000000000000000000000000000000000000000000000000000000000
  | 1=>0
  | 2=>0
  | 3=>0
  | 4=>0
  | 5=>0
  | 6=>0
  | _=>0
private def anchorRowsBlock58 (n:ℕ):ℕ:=
  match n % 8 with
  | 0=>0
  | 1=>0
  | 2=>0
  | 3=>0
  | 4=>0x2f1280000000000000000000008ada00000000000008acb0000000000000000000002e0c00000000000000000000000000000000000000000000000000000000000000000000000000000
  | 5=>0x15894a04a000000000000000003d6d0000000007acb000000000000000004e182a0c40000000000000000000000000000000000000000000000000000000000000000000000000000
  | 6=>0x9c4c48252112800000000376d1ab70d5a06ad1376580000000080414618a60d00000000000000000000000000000000000000000000000000000000000000000000000000000
  | _=>0x9c22471120130e8946ad9000017b68b9a05cd02f6580000d08270423e1a228b9305c000000000000000000000000000000000000000000000000000000000000000000000000
private def anchorRowsBlock59 (n:ℕ):ℕ:=
  match n % 8 with
  | 0=>0x9c214710a0088e444644c2d6c94b689db84ed0276894b2cb084604337171f0b9145c982e00000000000000000000000000000000000000000000000000000000000000000000
  | 1=>0x9c214710a0084e44264222b1112b6c85b440d020681109c9086524030171b8b8f85c8a2e4c170000000000000000000000000000000000000000000000000000000000000000
  | 2=>0x2ea79553e9c234711a0084e44264212b1092088798232de19690d898748044402917180b8dc5c7c2e4519a60d55020b810000000000000000000000000000000000000000000000000000
  | 3=>0x9e9e474fa008ce44664212b109208474422ec113670a0a0588036402217148b8c05c6e333e1aa304138200000000000000000000000000000000000000000000000000000000
  | 4=>0x20a78e53e64232b119208474422c21106a86b383c8028401b17110b8a466603538082004000000000000000000000000000000000000000000000000000000000000
  | 5=>0x69112c8912b0c79862ec2108286858287e1e3b16148e8a89056580934048000000000000000000000000000000000000000000000000000000000000000
  | 6=>0x14450822e330c138406c2029381820120c8c80c8016500b00000000000000000000000000000000000000000000000000000000000000000000
  | _=>0x368a174509a2e3f0c19840a2943d641c98120c8c0647c064c0b2e059b02c00000000000000000000000000000000000000000000000000000000000
private def anchorRowsBlock60 (n:ℕ):ℕ:=
  match n % 8 with
  | 0=>0x89143c8a1a45cb6144d0a1f858d298556c26b315478c0647c044c022d011a02cf016880b000000000000000000000000000000000000000000000000000
  | 1=>0xd2145b0a268810a9c716634b31a540e2347c9e4c022d011a00800000000000000000000000000000000000000000000000000000000000
  | 2=>0x69102e87144388d7242b3215410aa08d1c4e4f2d279a00800000000000000000000000000000000000000000000000000000000000
  | 3=>0x790e368700000ad7050b32854142a0a152564e00001a93cec9e0000000000000000000000000000000000000000000000000000000
  | 4=>0x890e000000000cd6e5eb92f5417aa0bd505eaa3327000000000864f000000000000000000000000000000000000000000000000000
  | 5=>0x6eb836541b2a0d9506ca9372b8000000000000000000000000000000000000000000000000000000000000000
  | 6=>0x7eb73d579eaa000007aa83d551f95c00000000000000000000000000000000000000000000000000000000000
  | _=>0x4557222a0000000004454a295c00000000000000000000000000000000000000000000000000000000000
private def anchorRowsBlock61 (n:ℕ):ℕ:=
  match n % 8 with
  | 0=>0x4d56a5abc00000000000025aa934ae0000000000000000000000000000000000000000000000000000000
  | 1=>0x29ab8000000000000000014cae0000000000000000000000000000000000000000000000000000000
  | 2=>0x2dab4000000000000000000000b657000000000000000000000000000000000000000000000000000
  | 3=>0
  | 4=>0
  | 5=>0
  | 6=>0
  | _=>0
private def anchorRowsBlock62 (n:ℕ):ℕ:=
  match n % 8 with
  | 0=>0
  | 1=>0
  | 2=>0
  | 3=>0
  | 4=>0
  | 5=>0
  | 6=>0
  | _=>0x1bb6800000000376580000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def anchorRowsBlock63 (n:ℕ):ℕ:=
  match n % 8 with
  | 0=>0x2212800000000000000000bdb400002f6580000000000000000210c00000000000000000000000000000000000000000000000000000000000000000000000000000
  | 1=>0xf0946c4a000000000a5b44edc276894b2c0000000034181d0c40000000000000000000000000000000000000000000000000000000000000000000000000000
  | 2=>0x684c2e2514128000042da206810b2c00004c412c18990d00000000000000000000000000000000000000000000000000000000000000000000000000000
  | 3=>0x68222d1113130809436da196e0cb446d963c42241a158b8c85c000000000000000000000000000000000000000000000000000000000000000000000000
  | 4=>0x21a78ed3e68232d11930887c44304c136d09340504e2c431d17120b8ac6664353a082104000000000000000000000000000000000000000000000000000000000000
  | 5=>0x6a9e2d4f9308c7c463022111105b78344c1e4016170e8cc906a581034080000000000000000000000000000000000000000000000000000000000000000
  | 6=>0x13a787d3e3023111185088159e10400f198b0d478204c1000000000000000000000000000000000000000000000000000000000000000000000
  | _=>0x3514128b85c30161208200b018902c6816000000000000000000000000000000000000000000000000000000000000000000000000
private def anchorRowsBlock64 (n:ℕ):ℕ:=
  match n % 8 with
  | 0=>0xa2284114188b88c30314c0eb60a0c8880c6016400b28058000000000000000000000000000000000000000000000000000000000000000
  | 1=>0x1b450ba284d171f850c4404d4e1cb30e548893c60043e0226059702cd8160000000000000000000000000000000000000000000000000000000
  | 2=>0x2688104386a1c2ab915540aaa8649e3e4f26010000000000000000000000000000000000000000000000000000000000000000
  | 3=>0x2e871443800003ab81c540e2a474ae000027279693c00000000000000000000000000000000000000000000000000000000000
  | 4=>0x36870000000004ab7235791aa08d544a57000000000d49e0000000000000000000000000000000000000000000000000000000
  | 5=>0x2b57152a0a952565700000000000000000000000000000000000000000000000000000000000000000000
  | 6=>0x335698abc000062aa332b8000000000000000000000000000000000000000000000000000000000000000
  | _=>0x1cab800000000392b8000000000000000000000000000000000000000000000000000000000000000
private def anchorRowsBlock65 (n:ℕ):ℕ:=
  match n % 8 with
  | 0=>0x20ab40000000000002095c00000000000000000000000000000000000000000000000000000000000
  | 1=>0
  | 2=>0
  | 3=>0
  | 4=>0
  | 5=>0
  | 6=>0
  | _=>0
private def anchorRowsBlock67 (n:ℕ):ℕ:=
  match n % 8 with
  | 0=>0
  | 1=>0
  | 2=>0x52da000014b2c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 3=>0x216d10b2c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 4=>0x15128000000001b6d0cb746d9600000000140c00000000000000000000000000000000000000000000000000000000000000000000000000000
  | 5=>0x8894384a000009b684d9600001a18100c40000000000000000000000000000000000000000000000000000000000000000000000000000
  | 6=>0x14a78853e344c14250712c2dba1acb12188c0d88020501000000000000000000000000000000000000000000000000000000000000000000000
  | _=>0x369e134f8613018960acc0a1b090406820000000000000000000000000000000000000000000000000000000000000000000000000
private def anchorRowsBlock68 (n:ℕ):ℕ:=
  match n % 8 with
  | 0=>0x6a84154400010409060480000000000000000000000000000000000000000000000000000000000000000000000000000
  | 1=>0x1a8a094502a32090f032c0502c4816340b00000000000000000000000000000000000000000000000000000000000000000000
  | 2=>0x5114208a0c4644a1c190e095805960449e300b20059402c00000000000000000000000000000000000000000000000000000000000
  | 3=>0x104386a1c000011570895c0000324f1f278000000000000000000000000000000000000000000000000000000000000000
  | 4=>0x144380000000019568bac064ae000000001393c00000000000000000000000000000000000000000000000000000000000
  | 5=>0xfab87cae000000000000000000000000000000000000000000000000000000000000000000000000
  | 6=>0x13ab400004e5700000000000000000000000000000000000000000000000000000000000000000000
  | _=>0
private def anchorRowsBlock71 (n:ℕ):ℕ:=
  match n % 8 with
  | 0=>0x21b5c00000000000021b28000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 1=>0xedae000000001db28000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 2=>0xd5ae66d8000019b50d59400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 3=>0x5ad72c5e1634cb59400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 4=>0x38238000000005048256c12af095a84eca000000000d85e000000000000000000000000000000000000000000000000000000000000000000000000
  | 5=>0x1811ca88e000020240f2f079a63eca0000140bcb85e000000000000000000000000000000000000000000000000000000000000000000000000
  | 6=>0xa08e44471c240c1245d782ed41b62100bc9864000000000000000000000000000000000000000000000000000000000000000000000000
  | _=>0x374e97a74a00e42051a238a120442820d314120c0c87c1a4c0f2e071b03800000000000000000000000000000000000000000000000000000000000
private def anchorRowsBlock72 (n:ℕ):ℕ:=
  match n % 8 with
  | 0=>0xa53a429d1a0389814309214140d0408834601e400e28070000000000000000000000000000000000000000000000000000000000000000
  | 1=>0x1b5009a8c30a60a730577051b44822341100000000000000000000000000000000000000000000000000000000000000000000
  | 2=>0x4ea01f500ba8c40a61253047a03a1c38d82c111e089304400000000000000000000000000000000000000000000000000000000000
  | 3=>0xd2265913248b0eb8c59c61f150c2a04a0438f42a5e1c2f92028b014680a000000000000000000000000000000000000000000000000000
  | 4=>0x2144cea2665162b719238c762a2d1813520816844ac2a7b1c3011978a8be640a3a0521028000000000000000000000000000000000000000000
  | 5=>0x15c5492303d0d1a810bab05cb632561d2b11984a8c0625e000000000000000000000000000000000000000000000000000
  | 6=>0x19460b21a4d0d00000faac78b43e55000012958ac9a6261000000000000000000000000000000000000000000000000000
  | _=>0x1d434d21a0000000013aac95584a5b272a800000000664d392680000000000000000000000000000000000000000000000
private def anchorRowsBlock73 (n:ℕ):ℕ:=
  match n % 8 with
  | 0=>0x2143400000000000000000b55600002d2a8000000000000000020934000000000000000000000000000000000000000000
  | 1=>0xd556000000001a95400000000000000000000000000000000000000000000000000000000000
  | 2=>0
  | 3=>0
  | 4=>0
  | 5=>0
  | 6=>0
  | _=>0
private def anchorRowsBlock74 (n:ℕ):ℕ:=
  match n % 8 with
  | 0=>0
  | 1=>0
  | 2=>0
  | 3=>0
  | 4=>0
  | 5=>0
  | 6=>0xbad70000000000000000000002eb28000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | _=>0x556b800000000000000002ab28000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def anchorRowsBlock75 (n:ℕ):ℕ:=
  match n % 8 with
  | 0=>0x4f6ba6b6000000000000026b513d9400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 1=>0x23b5d1978000000002334d1d9400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 2=>0x21120fdb07ebc00001faecfda882ca0000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 3=>0xe89070bc385d9c2ece1a672ca0000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 4=>0x8c47000000000d8906449315e18aecc57662d43562000000000882f00000000000000000000000000000000000000000000000000000000000000000000
  | 5=>0x3e239c11c00005c482b0a152eca97654d32d6200000d85e782f00000000000000000000000000000000000000000000000000000000000000000000
  | 6=>0x1b11cc08e54482624920508d7646bb256314b10b85e683200000000000000000000000000000000000000000000000000000000000000000000
  | _=>0x1b010bc0a504722240f850742638bb1e629109098645a0c34060000000000000000000000000000000000000000000000000000000000000000
private def anchorRowsBlock76 (n:ℕ):ℕ:=
  match n % 8 with
  | 0=>0x8a9d3d4e9b01cbc08500421028d12460282c13175d0d8207c184c0c2d069a03cf01c880e000000000000000000000000000000000000000000000000000
  | 1=>0x1ba74bd3a500721020d0184ce0221510750a17060c63e0d260797038d81c0000000000000000000000000000000000000000000000000000000
  | 2=>0x52a021518d14c4ce81a720b7886bb448ce306d20089404400000000000000000000000000000000000000000000000000000000000
  | 3=>0xd5405aa025518f14c5ca620530a7f061dc3d062a6a1c3612044b0226811000000000000000000000000000000000000000000000000000
  | 4=>0x20a80e54062a32a291194870a02a500f7d063cc390826841a33109a0a0d660113808a0044000000000000000000000000000000000000000000
  | 5=>0x4e89a344cfa2c6ee3307194b8889c436e2166f899d444fc2a791a3c90974a0ba5e5e362f9f02918149c0a0000000000000000000000000000000000
  | 6=>0xb9135489a645915c67ce3377118388a5c444e21d818d1505cfe2e811c3d109e4a0ba5e5d362e9e97910be980a54052e0280000000000000000000000000
  | _=>0x1bb88c1c45315248210a9078b23c5a1f2b119eca0f45e5d362e9e97510ba965e0000000000000000000000000000000000
private def anchorRowsBlock77 (n:ℕ):ℕ:=
  match n % 8 with
  | 0=>0x1f388de2a61182c811440895584a59252d93958acac5e7b36301e97510ba965d0000000000000000000000000000000000
  | 1=>0x22c54fa30710d348100000b55658592c2d1695400006656372b1e98510c0965d0000000000000000000000000000000000
  | 2=>0x264611a1a810d000000000d55666ac332c9996cd4aa000000001f959149a96610000000000000000000000000000000000
  | 3=>0x2a4353a1a0000000000000000076ab000000000ecaa000000000000000009a4d5326800000000000000000000000000000
  | 4=>0x2e43400000000000000000000086ab000000000000086550000000000000000000002d9340000000000000000000000000
  | 5=>0
  | 6=>0
  | _=>0
private def anchorRowsBlock79 (n:ℕ):ℕ:=
  match n % 8 with
  | 0=>0x2caf00000000000002caec000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 1=>0x1497600000000292ec000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 2=>0x5024000012d7896bb000025aed2d7600004f62000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 3=>0x24120000088bb000000001117600004762000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 4=>0x2212100927c143d5d80000f5767abb3f6321b100000000000000000000000000000000000000000000000000000000000000000000000000000
  | 5=>0xf090721437098000000006cbb38629db100000000000000000000000000000000000000000000000000000000000000000000000000000
  | 6=>0x6849320a1804c00005ebb315d19b180000000000000000000000000000000000000000000000000000000000000000000000000000
  | _=>0x440200000000000002d0a1584c000000002a5d163140000000000002103000000000000000000000000000000000000000000000000000000000000
private def anchorRowsBlock80 (n:ℕ):ℕ:=
  match n % 8 with
  | 0=>0x44021e810d808000000001305090260000235d12ae80000000034061d83108180000000000000000000000000000000000000000000000000000000
  | 1=>0xd8085e042803109c07c2a3a131c5e8f39088b84c632d061a03000000000000000000000000000000000000000000000000000000000000
  | 2=>0x2803109b86cde3015175e8bbb06dca406226318000000000000000000000000000000000000000000000000000000000000000
  | 3=>0x109d06ce20000127e09bb40000346420338000000000000000000000000000000000000000000000000000000000000000
  | 4=>0x21a80ed4066a32c299294c78a62e74127c88bc450ec2c861d32919a8a8d864113a08a1044000000000000000000000000000000000000000000
  | 5=>0x4f5023a80fd4670523129151408ca038501670893cc4cf02a871a4210998a0cc5e6836359f04518229c110000000000000000000000000000000000
  | 6=>0x7a52362817940000000001b700b3f400002a8a1a420000000005a6634331d9a0000000000000000000000000000000000000000000
  | _=>0x129c686e23c710000000000000226f8eba069ce327d1c3c909e400005a5d342e9d97508ba00000000000000000000000000000000000000
private def anchorRowsBlock81 (n:ℕ):ℕ:=
  match n % 8 with
  | 0=>0x2c38d45c494e200000000000005ce2296f9237c84ea3e7c1f3f119e4a0f25a79342e9d97508ba925d0000000000000000000000000000000000
  | 1=>0xf1c46ae2306f95c0c00004a7f253f80000a8f45e79343c9d97508ba925d502eab9740000000000000000000000000
  | 2=>0x253890dc478e2378199410000000002c2c800000000627b363d1d9e508ba925d502eab97578baca5d00000000000000000
  | 3=>0x28b8929c400003e821d40800000000332c9996400000000392b1e9ec0000000000002b97578baca5d00000000000000000
  | 4=>0x2c388000000004681214080000000000001d1640000000000002095914ac00000000000000000ca5d00000000000000000
  | 5=>0x4e81000000000000000002096504b2000000000000000009a560000000000000000000000000000000000
  | 6=>0
  | _=>0
private def anchorRowsBlock83 (n:ℕ):ℕ:=
  match n % 8 with
  | 0=>0x32aec00000000000032aec000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 1=>0
  | 2=>0xbc480000000015d7600000000000015d76000000002eb100000000000000000000000000000000000000000000000000000000000000000000000000000
  | 3=>0x562400000000000000000000000000000000002ab100000000000000000000000000000000000000000000000000000000000000000000000000000
  | 4=>0x2712530289413000000000000092bb4b5d26b180000000000000000000000000000000000000000000000000000000000000000000000000000
  | 5=>0x11c288a1300000000000000000445d233140000000000000000000000000000000000000000000000000000000000000000000000000000
  | 6=>0x80143e0980000000000003d5d1fae80000000000000000000000000000000000000000000000000000000000000000000000000000
  | _=>0x3909800000000000000001c2e80000000000000000000000000000000000000000000000000000000000000000000000000000
private def anchorRowsBlock84 (n:ℕ):ℕ:=
  match n % 8 with
  | 0=>0xa4040000000000000000000001904c00000000000018ae8000000000000000000000a00c000000000000000000000000000000000000000000000000000
  | 1=>0x2201000000000000016854ac2600000000152e8b1c8000000000000108180000000000000000000000000000000000000000000000000000000
  | 2=>0x6c062f37149bc982a4813235e91af495cc52e52e311a18c00000000000000000000000000000000000000000000000000000000000
  | 3=>0x2f37149b800003e701e5f0f3a87dd6000028311718800000000000000000000000000000000000000000000000000000000000
  | 4=>0x149c4000000001a7c8cbc46dda000000001419000000000000000000000000000000000000000000000000000000000000
  | 5=>0x33299614c94e83e711a7c8c3f065da36ed1e42921a4acca626a000000000000000000000000000000000000000000000000000
  | 6=>0xbaa0555026a8d18a47e52382818940a8a046511d708c3f861ea34771d4190a1ca0cc5e6636331e9a110d698115408ae0440000000000000000000000000
  | _=>0x88503d281b140bca0000022700ebe869e634f31c4210a1000005a6634331d99908cc00000000000000000000000000000000000000
private def anchorRowsBlock85 (n:ℕ):ℕ:=
  match n % 8 with
  | 0=>0x92500000000000000000000001138079e400001d4490a100000000000000000000008e660000000000000000000000000000000000
  | 1=>0x159c40000000000000000000002e6f94b7c91d20000000011a00a0f25a7900000000000008e5d4e2e800000000000000000000000000000
  | 2=>0x323880000000000000000000000000356f9837cadd050e7273e139f4a8f25e79343c8000000008e5d4e2eaa9740000000000000000000000000
  | 3=>0x3c6f9bb7cc9be00002d3e169f000006279363c9d9e400008e5d4e2eaa97570ba000000000000000000000
  | 4=>0x90e2436f9f37c000000000000199fc0000000000001e9e508f28e794e2eaa97570bac65d00000000000000000
  | 5=>0x159c40000000022c0c000000000000000000000000000000000110f400000000000000000000000003897400000000
  | 6=>0x32388000000000000264100000000000000000104b200000000000000000967b000000000000000000000000000000fe5d
  | _=>0x2a408000000000000000000000000000000000000000000532b000000000000000000000000000000
private def anchorRowsBlock86 (n:ℕ):ℕ:=
  match n % 8 with
  | 0=>0x2e4080000000000000000000009e590000000000000000000002d9580000000000000000000000000
  | 1=>0
  | 2=>0
  | 3=>0
  | 4=>0
  | 5=>0
  | 6=>0
  | _=>0
private def anchorRowsBlock87 (n:ℕ):ℕ:=
  match n % 8 with
  | 0=>0
  | 1=>0
  | 2=>0
  | 3=>0
  | 4=>0x2d0516026000000000000000000000575d2cae80000000000000000000000000000000000000000000000000000000000000000000000000000
  | 5=>0x14c260000000000000000000000000292e80000000000000000000000000000000000000000000000000000000000000000000000000000
  | 6=>0x981300000000000000000000025ae80000000000000000000000000000000000000000000000000000000000000000000000000000
  | _=>0
private def anchorRowsBlock88 (n:ℕ):ℕ:=
  match n % 8 with
  | 0=>0
  | 1=>0x1c84c00000000000000000e174000000000000000000000000000000000000000000000000000000000000000000000000
  | 2=>0x1a054c8266013000017af4c57466e600000000000000000000000000000000000000000000000000000000000000000000
  | 3=>0x7a6e373700000b4e056152a5e952f4a9d45ae500001b188f0c40000000000000000000000000000000000000000000000000000000
  | 4=>0x37370000000004e6f255f12af495d84eeb000000000d8c40000000000000000000000000000000000000000000000000000000
  | 5=>0x103f085da000000000000000000000000000000000000000000000000000000000000000000000000
  | 6=>0x199d0b4e24e710000103e47de242ed000013208b0ce6469000000000000000000000000000000000000000000000000000
  | _=>0x134a48c503f281c140c4a25451247d903e47dde3ef0223b12218a5065e6a36331e99910cc96680000000000000000000000000000000000
private def anchorRowsBlock89 (n:ℕ):ℕ:=
  match n % 8 with
  | 0=>0x965044281e940d8a05e5029701238481e640f3213c11a1ca1085a8434331d99908cc92660000000000000000000000000000000000
  | 1=>0xa050492800000000000002e7014b8091fa0000000011a28a1085a8400000000000008e664e33000000000000000000000000000000
  | 2=>0x17380a5f44cf2000012a20a1085a84000000000000000000000000000000000000000000000000000
  | 3=>0x1ab7cc1be58e7000000000acfc5e79343c80000000000000000000000000000000000000000000000
  | 4=>0x1e37cddbe64e900000000000006280363c9d9e4000000000000000000000c25d00000000000000000
  | 5=>0x486fa1b7cf9be000000001a9f0d4f8000000001e9e508f28e790000000000000c25d682e8000000000000
  | 6=>0x4f6fa537d15be0000000000000ecf8000000000000110f292794e3c800000000c25d682eb797400000000
  | _=>0x131be000000000000000000000000000000000096790000000000000000000000000000000000
private def anchorRowsBlock91 (n:ℕ):ℕ:=
  match n % 8 with
  | 0=>0
  | 1=>0
  | 2=>0
  | 3=>0
  | 4=>0x3304c0000000000000000000000000000032ae80000000000000000000000000000000000000000000000000000000000000000000000000000
  | 5=>0
  | 6=>0
  | _=>0
private def anchorRowsBlock92 (n:ℕ):ℕ:=
  match n % 8 with
  | 0=>0
  | 1=>0
  | 2=>0x2004cf8260000000000000f5747eba00000000000000000000000000000000000000000000000000000000000000000000
  | 3=>0x1d9c0e42a6e13000000000d97a70e43b728000000000000000000000000000000000000000000000000000000000000000
  | 4=>0x8a6e000000000d4de6415315e98af4c57a62ec35728000000008862000000000000000000000000000000000000000000000000000
  | 5=>0x2c7b962f8b1d45aeb00000000000000000000000000000000000000000000000000000000000000000000
  | 6=>0x143e4000052ed00000000000000000000000000000000000000000000000000000000000000000000
  | _=>0x1d9c4d4e200000000143e499f84eed297680000000068643a3380000000000000000000000000000000000000000000000
private def anchorRowsBlock93 (n:ℕ):ℕ:=
  match n % 8 with
  | 0=>0x9a5046281f944e0a262742c7c143e499f84cef277694bb4b10a608637329e9a910cc96660000000000000000000000000000000000
  | 1=>0x164a0a4504b2822140f4a06c50307095b8400004cf5267a80000ad065e8734421d99908cc926650332b9980000000000000000000000000
  | 2=>0xae5050282494000000000357018380adf450f32879943cca9085e8434420000000008e664e332a9980000000000000000000000000
  | 3=>0x1ab80c1c058f2000000000ad125e84344200000000000000000000000000000000000000000000000
  | 4=>0xd5c060fd00000000000005e8a344200000000000000000000000000000000000000000000000
  | 5=>0xf1be6ee83473800000000667d363c9d9e4000000000000000000000000000000000000000000
  | 6=>0x2437d0dbe7cdf3a738000000000000393f1e9e508f28e790000000000000000000000000000000000
  | _=>0x27b7d29be8adf0000000000000000000000000110f292794e3c800000000000000000000000000000
private def anchorRowsBlock94 (n:ℕ):ℕ:=
  match n % 8 with
  | 0=>0x2b37d45be98df0000000000000867c00000000000009679503caa9e4000000000000000000000f65d
  | 1=>0x161be0000000000000000000000000000000000000000002b9e40000000000000000000000000
  | 2=>0
  | 3=>0
  | 4=>0
  | 5=>0
  | 6=>0
  | _=>0
private def anchorRowsBlock96 (n:ℕ):ℕ:=
  match n % 8 with
  | 0=>0
  | 1=>0
  | 2=>0x2604c00000000000000000000096ba00000000000000000000000000000000000000000000000000000000000000000000
  | 3=>0x2385514260000000000000000088ba46720000000000000000000000000000000000000000000000000000000000000000
  | 4=>0x219bd002a7c133d5e80000f57a7abd3f7321b9400000000000000000000000000000000000000000000000000000000000
  | 5=>0x7270385f1c2f4e17a70ea39758000000000000000000000000000000000000000000000000000000000000000
  | 6=>0x347b19af8000066ec35758000000000000000000000000000000000000000000000000000000000000000
  | _=>0
private def anchorRowsBlock97 (n:ℕ):ℕ:=
  match n % 8 with
  | 0=>0x219c400000000000000000b9f200002f768000000000000000021190000000000000000000000000000000000000000000
  | 1=>0x4d28a3144fce87271347c00000b9f25aef2d7817bb40000688238429f1a514ca966a0000000000000000000000000000000000
  | 2=>0x3394180a0b25052282594110a07a513770993ec000000002d77800000000648637419da1d08cc926650332b99978ccca6600000000000000000
  | 3=>0xbc5057282814124a000003c701bb80c9c200002e79973cc0000628736421da1000008e664e332a99970cc000000000000000000000
  | 4=>0xc6500000000000000000000001e380ddc064fd0000000000000628a36421da10000000000000000000000c26600000000000000000
  | 5=>0xf1c06efa3479000000000668836421da10000000000000000000000000000000000000000000
  | 6=>0x78e03879000000000000037449da10000000000000000000000000000000000000000000
  | _=>0x121be86df3e74800000000000000001ea0108f28e790000000000000000000000000000000000
private def anchorRowsBlock98 (n:ℕ):ℕ:=
  match n % 8 with
  | 0=>0x13dbe94df45742139c000000000000209f510f292794e3c800000000000000000000000000000
  | 1=>0x159bea2df4c6f800000000000000000000000009679503caa9e40000000000000000000000000
  | 2=>0x3137d75beb0df000000000000000000000000000000000000002b9e570f2c27900000000000000000
  | 3=>0xbedf000000000000000000000000000000000000000000178f2000000000000000000000
  | 4=>0xccdf00000000000000000000000000000000000000000000000ca7900000000000000000
  | 5=>0
  | 6=>0
  | _=>0
private def anchorRowsBlock100 (n:ℕ):ℕ:=
  match n % 8 with
  | 0=>0
  | 1=>0
  | 2=>0
  | 3=>0x2984c0000000000000000000000000525d0000000000000000000000000000000000000000000000000000000000000000
  | 4=>0x2705530269413000000000000092bd4b5d26b9800000000000000000000000000000000000000000000000000000000000
  | 5=>0x11ce00000445e80000000088bd000023b9400000000000000000000000000000000000000000000000000000000000
  | 6=>0x826f3f5f1faf400007ebd3f7620bac00000000000000000000000000000000000000000000000000000000000
  | _=>0x1d3dc000000003b758000000000000000000000000000000000000000000000000000000000000000
private def anchorRowsBlock101 (n:ℕ):ℕ:=
  match n % 8 with
  | 0=>0
  | 1=>0xd9f2000000001bbb400000000000000000000000000000000000000000000000000000000000
  | 2=>0x269d11ce28271000000000d9f268fc34779abb4ddda000000002020918ce98690000000000000000000000000000000000
  | 3=>0x19ca0c050592800000000000003e7d9d3e00000000034779a3bc000000003a429f2180000000000002b99978ccca6600000000000000000
  | 4=>0xca505e282b94140a0925043701f3840000000000001a3d40000000000001ea1d09088e844e332a99970ccc66600000000000000000
  | 5=>0xd45063280000000000000487021b80f9c0000000001b3ccd9e6000000001ea1109088e840000000000000c26668330000000000000
  | 6=>0x243810dc07ce03a79000000000000039449ea1109088e840000000000000000000000000000000000
  | _=>0x121c086e03e7e800000000000000001ea2909088e840000000000000000000000000000000000
private def anchorRowsBlock102 (n:ℕ):ℕ:=
  match n % 8 with
  | 0=>0x90e00000203c80000000000001fa2000008e840000000000000000000000000000000000
  | 1=>0x9edf00002339c0000000000000000114fc00004e3c800000000000000000000000000000
  | 2=>0xacdf0000263a4000000000000000000000968000002a9e40000000000000000000000000
  | 3=>0x189bebadf586f80000000000000000000000000000000002b9e570f2c27900000000000000000
  | 4=>0x1a5bec8df5f6f80000000000000000000000000000000000000178f2c679683c8000000000000
  | 5=>0x666f8000000000000000000000000000000000000000000ca7900000000000000000
  | 6=>0
  | _=>0
private def anchorRowsBlock104 (n:ℕ):ℕ:=
  match n % 8 with
  | 0=>0
  | 1=>0
  | 2=>0
  | 3=>0
  | 4=>0x2d04d6026000000000000000000000575d2cae800000000000000000000000000000000000000000000000000000000000
  | 5=>0x2a9c0000000000000000000000000000000000155ca0000000000000000000000000000000000000000000000000000000
  | 6=>0x13cde00004b5ea5af4000096bd4b5e800013dca0000000000000000000000000000000000000000000000000000000
  | _=>0x467ba32f800000000467523bac00000000000000000000000000000000000000000000000000000000000
private def anchorRowsBlock105 (n:ℕ):ℕ:=
  match n % 8 with
  | 0=>0x213d800000000000021bac00000000000000000000000000000000000000000000000000000000000
  | 1=>0
  | 2=>0
  | 3=>0x2a9c53ce20000000000000000078f9000000000f5da000000000000000009c645433800000000000000000000000000000
  | 4=>0xce5000000000000000000467c213e00000000000001dbbc00000000000021209190a00000000000000000ca6600000000000000000
  | 5=>0x1cca0000000000000000000000000022b840000000000000000000000000000000001150600000000000000000000000003899800000000
  | 6=>0xe2506a2831940000000004f702538115c00000000000000f1e60000000000001110892844e42000000000c26668333799800000000
  | _=>0x27b8129c08ae000000000000000000000000001110892844e42000000000000000000000000000000
private def anchorRowsBlock106 (n:ℕ):ℕ:=
  match n % 8 with
  | 0=>0x13dc094e0457d213c800000000000020a21110892844e42000000000000000000000000000000
  | 1=>0x9ee00000233c800000000000000001151200004e42000000000000000000000000000000
  | 2=>0
  | 3=>0x139ce000000000000000009a7d0000000000000000000000000000000000
  | 4=>0xc4df00000000151ce000000000000000000000533f000000000c27900000000000000000
  | 5=>0xd2df000000000000000000000000000000000000000000000000000683c8000000000000
  | 6=>0xe0df00003337c00000000000000000000000000000000000000ca790000379e400000000
  | _=>0x726f800000000000000000000000000000000000000000000000000389e400000000
private def anchorRowsBlock108 (n:ℕ):ℕ:=
  match n % 8 with
  | 0=>0
  | 1=>0
  | 2=>0
  | 3=>0
  | 4=>0x3304c0000000000000000000000000000032ae800000000000000000000000000000000000000000000000000000000000
  | 5=>0
  | 6=>0x2e9bc00000000575e8000000000000575e800000000bae5000000000000000000000000000000000000000000000000000
  | _=>0x292f400000000525e8000000000000000000000000000000000000000000000000000000000000000
private def anchorRowsBlock109 (n:ℕ):ℕ:=
  match n % 8 with
  | 0=>0x4e7b26af800000000000026bb13dd60000000000000000000000000000000000000000000000000000000
  | 1=>0
  | 2=>0
  | 3=>0
  | 4=>0x2e9c400000000000000000000088f900000000000008aed0000000000000000000002e1900000000000000000000000000
  | 5=>0x4e7c00000000000000000213bd09de000000000000000009c820000000000000000000000000000000000
  | 6=>0x4094000000000000000000000000000000263ec0000000000000000109de000000000000000009886000000000000000000000000000000fe66
  | _=>0x131c2000000000000000000000000000000000096870000000000000000000000000000000000
private def anchorRowsBlock110 (n:ℕ):ℕ:=
  match n % 8 with
  | 0=>0xfa500000000000000000000002b38145c098e0000000000000088f30000000000000968450422aa10000000000000000000000f666
  | 1=>0x159c0a2e04c7000000000000000000000000000968450422aa100000000000000000000000000
  | 2=>0xace00000263f4000000000000000000000968a00002aa100000000000000000000000000
  | 3=>0x139e4000000000000000009a880000000000000000000000000000000000
  | 4=>0
  | 5=>0
  | 6=>0xb8e70000000000000000000002d9f40000000000000000000000000
  | _=>0
private def anchorRowsBlock111 (n:ℕ):ℕ:=
  match n % 8 with
  | 0=>0xf8df0000000000000000000000000000000000000000000000000000000000000000f679
  | 1=>0
  | 2=>0x4037c0000000000000000000000000000000000000000000000000000000fe79
  | 3=>0
  | 4=>0
  | 5=>0
  | 6=>0
  | _=>0
private def anchorRowsBlock113 (n:ℕ):ℕ:=
  match n % 8 with
  | 0=>0x2caf40000000000002caf400000000000000000000000000000000000000000000000000000000000
  | 1=>0x2a3dc0000000000000000155d60000000000000000000000000000000000000000000000000000000
  | 2=>0
  | 3=>0
  | 4=>0
  | 5=>0
  | 6=>0
  | _=>0x2a3e00000000000000000000000000000000000000000005442800000000000000000000000000000
private def anchorRowsBlock114 (n:ℕ):ℕ:=
  match n % 8 with
  | 0=>0
  | 1=>0x161c00000000000000000000000000000000000000000002ba100000000000000000000000000
  | 2=>0x3138175c0b0e0000000000000000000000000000000000000002ba117108c28400000000000000000
  | 3=>0x189c0bae0587000000000000000000000000000000000002ba117108c28400000000000000000
  | 4=>0xc4e000000000151e40000000000000000000005344800000000c28400000000000000000
  | 5=>0
  | 6=>0
  | _=>0
private def anchorRowsBlock117 (n:ℕ):ℕ:=
  match n % 8 with
  | 0=>0x32af400000000000032af400000000000000000000000000000000000000000000000000000000000
  | 1=>0
  | 2=>0x2e3d8000000000000000000000baeb000000000000000000000000000000000000000000000000000
  | 3=>0
  | 4=>0
  | 5=>0
  | 6=>0
  | _=>0
private def anchorRowsBlock118 (n:ℕ):ℕ:=
  match n % 8 with
  | 0=>0x2e3e0000000000000000000000a0ef0000000000000000000002e2080000000000000000000000000
  | 1=>0
  | 2=>0
  | 3=>0xbee000000000000000000000000000000000000000000017908000000000000000000000
  | 4=>0x1a5c0c8e05f700000000000000000000000000000000000000017908c68468420000000000000
  | 5=>0xd2e000000000000000000000000000000000000000000000000000068420000000000000
  | 6=>0xb8f20000000000000000000002da200000000000000000000000000
  | _=>0
private def anchorRowsBlock122 (n:ℕ):ℕ:=
  match n % 8 with
  | 0=>0
  | 1=>0
  | 2=>0
  | 3=>0
  | 4=>0xcce000000000000000000000000000000000000000000000000ca8400000000000000000
  | 5=>0x66700000000000000000000000000000000000000000000ca8400000000000000000
  | 6=>0xe0e000003338000000000000000000000000000000000000000ca84000037a1000000000
  | _=>0
private def anchorRowsBlock126 (n:ℕ):ℕ:=
  match n % 8 with
  | 0=>0
  | 1=>0
  | 2=>0
  | 3=>0
  | 4=>0
  | 5=>0
  | 6=>0
  | _=>0x727000000000000000000000000000000000000000000000000000038a1000000000
private def anchorRowsBlock127 (n:ℕ):ℕ:=
  match n % 8 with
  | 0=>0xf8e00000000000000000000000000000000000000000000000000000000000000000f684
  | 1=>0
  | 2=>0
  | 3=>0
  | 4=>0
  | 5=>0
  | 6=>0
  | _=>0
private def anchorRowsBlock135 (n:ℕ):ℕ:=
  match n % 8 with
  | 0=>0
  | 1=>0
  | 2=>0x403800000000000000000000000000000000000000000000000000000000fe84
  | 3=>0
  | 4=>0
  | 5=>0
  | 6=>0
  | _=>0
def anchorRowsTree8_0 (n:ℕ):ℕ:=
  match (n / 8) % 8 with
  | 0=>anchorRowsBlock0 n
  | 1=>0
  | 2=>anchorRowsBlock2 n
  | 3=>0
  | 4=>0
  | 5=>0
  | 6=>0
  | _=>0
def anchorRowsTree8_1 (n:ℕ):ℕ:=
  match (n / 8) % 8 with
  | 0=>0
  | 1=>anchorRowsBlock9 n
  | 2=>anchorRowsBlock10 n
  | 3=>anchorRowsBlock11 n
  | 4=>0
  | 5=>anchorRowsBlock13 n
  | 6=>anchorRowsBlock14 n
  | _=>anchorRowsBlock15 n
def anchorRowsTree8_2 (n:ℕ):ℕ:=
  match (n / 8) % 8 with
  | 0=>0
  | 1=>anchorRowsBlock17 n
  | 2=>anchorRowsBlock18 n
  | 3=>anchorRowsBlock19 n
  | 4=>0
  | 5=>anchorRowsBlock21 n
  | 6=>anchorRowsBlock22 n
  | _=>anchorRowsBlock23 n
def anchorRowsTree8_3 (n:ℕ):ℕ:=
  match (n / 8) % 8 with
  | 0=>anchorRowsBlock24 n
  | 1=>anchorRowsBlock25 n
  | 2=>anchorRowsBlock26 n
  | 3=>anchorRowsBlock27 n
  | 4=>anchorRowsBlock28 n
  | 5=>anchorRowsBlock29 n
  | 6=>anchorRowsBlock30 n
  | _=>anchorRowsBlock31 n
def anchorRowsTree8_4 (n:ℕ):ℕ:=
  match (n / 8) % 8 with
  | 0=>anchorRowsBlock32 n
  | 1=>anchorRowsBlock33 n
  | 2=>anchorRowsBlock34 n
  | 3=>anchorRowsBlock35 n
  | 4=>anchorRowsBlock36 n
  | 5=>anchorRowsBlock37 n
  | 6=>anchorRowsBlock38 n
  | _=>anchorRowsBlock39 n
def anchorRowsTree8_5 (n:ℕ):ℕ:=
  match (n / 8) % 8 with
  | 0=>anchorRowsBlock40 n
  | 1=>anchorRowsBlock41 n
  | 2=>anchorRowsBlock42 n
  | 3=>anchorRowsBlock43 n
  | 4=>anchorRowsBlock44 n
  | 5=>0
  | 6=>anchorRowsBlock46 n
  | _=>anchorRowsBlock47 n
def anchorRowsTree8_6 (n:ℕ):ℕ:=
  match (n / 8) % 8 with
  | 0=>anchorRowsBlock48 n
  | 1=>0
  | 2=>anchorRowsBlock50 n
  | 3=>anchorRowsBlock51 n
  | 4=>anchorRowsBlock52 n
  | 5=>anchorRowsBlock53 n
  | 6=>anchorRowsBlock54 n
  | _=>anchorRowsBlock55 n
def anchorRowsTree8_7 (n:ℕ):ℕ:=
  match (n / 8) % 8 with
  | 0=>anchorRowsBlock56 n
  | 1=>anchorRowsBlock57 n
  | 2=>anchorRowsBlock58 n
  | 3=>anchorRowsBlock59 n
  | 4=>anchorRowsBlock60 n
  | 5=>anchorRowsBlock61 n
  | 6=>anchorRowsBlock62 n
  | _=>anchorRowsBlock63 n
def anchorRowsTree8_8 (n:ℕ):ℕ:=
  match (n / 8) % 8 with
  | 0=>anchorRowsBlock64 n
  | 1=>anchorRowsBlock65 n
  | 2=>0
  | 3=>anchorRowsBlock67 n
  | 4=>anchorRowsBlock68 n
  | 5=>0
  | 6=>0
  | _=>anchorRowsBlock71 n
def anchorRowsTree8_9 (n:ℕ):ℕ:=
  match (n / 8) % 8 with
  | 0=>anchorRowsBlock72 n
  | 1=>anchorRowsBlock73 n
  | 2=>anchorRowsBlock74 n
  | 3=>anchorRowsBlock75 n
  | 4=>anchorRowsBlock76 n
  | 5=>anchorRowsBlock77 n
  | 6=>0
  | _=>anchorRowsBlock79 n
def anchorRowsTree8_10 (n:ℕ):ℕ:=
  match (n / 8) % 8 with
  | 0=>anchorRowsBlock80 n
  | 1=>anchorRowsBlock81 n
  | 2=>0
  | 3=>anchorRowsBlock83 n
  | 4=>anchorRowsBlock84 n
  | 5=>anchorRowsBlock85 n
  | 6=>anchorRowsBlock86 n
  | _=>anchorRowsBlock87 n
def anchorRowsTree8_11 (n:ℕ):ℕ:=
  match (n / 8) % 8 with
  | 0=>anchorRowsBlock88 n
  | 1=>anchorRowsBlock89 n
  | 2=>0
  | 3=>anchorRowsBlock91 n
  | 4=>anchorRowsBlock92 n
  | 5=>anchorRowsBlock93 n
  | 6=>anchorRowsBlock94 n
  | _=>0
def anchorRowsTree8_12 (n:ℕ):ℕ:=
  match (n / 8) % 8 with
  | 0=>anchorRowsBlock96 n
  | 1=>anchorRowsBlock97 n
  | 2=>anchorRowsBlock98 n
  | 3=>0
  | 4=>anchorRowsBlock100 n
  | 5=>anchorRowsBlock101 n
  | 6=>anchorRowsBlock102 n
  | _=>0
def anchorRowsTree8_13 (n:ℕ):ℕ:=
  match (n / 8) % 8 with
  | 0=>anchorRowsBlock104 n
  | 1=>anchorRowsBlock105 n
  | 2=>anchorRowsBlock106 n
  | 3=>0
  | 4=>anchorRowsBlock108 n
  | 5=>anchorRowsBlock109 n
  | 6=>anchorRowsBlock110 n
  | _=>anchorRowsBlock111 n
def anchorRowsTree8_14 (n:ℕ):ℕ:=
  match (n / 8) % 8 with
  | 0=>0
  | 1=>anchorRowsBlock113 n
  | 2=>anchorRowsBlock114 n
  | 3=>0
  | 4=>0
  | 5=>anchorRowsBlock117 n
  | 6=>anchorRowsBlock118 n
  | _=>0
def anchorRowsTree8_15 (n:ℕ):ℕ:=
  match (n / 8) % 8 with
  | 0=>0
  | 1=>0
  | 2=>anchorRowsBlock122 n
  | 3=>0
  | 4=>0
  | 5=>0
  | 6=>anchorRowsBlock126 n
  | _=>anchorRowsBlock127 n
def anchorRowsTree8_16 (n:ℕ):ℕ:=
  match (n / 8) % 8 with
  | 0=>0
  | 1=>0
  | 2=>0
  | 3=>0
  | 4=>0
  | 5=>0
  | 6=>0
  | _=>anchorRowsBlock135 n
def anchorRowsTree64_0 (n:ℕ):ℕ:=
  match (n / 64) % 8 with
  | 0=>anchorRowsTree8_0 n
  | 1=>anchorRowsTree8_1 n
  | 2=>anchorRowsTree8_2 n
  | 3=>anchorRowsTree8_3 n
  | 4=>anchorRowsTree8_4 n
  | 5=>anchorRowsTree8_5 n
  | 6=>anchorRowsTree8_6 n
  | _=>anchorRowsTree8_7 n
def anchorRowsTree64_1 (n:ℕ):ℕ:=
  match (n / 64) % 8 with
  | 0=>anchorRowsTree8_8 n
  | 1=>anchorRowsTree8_9 n
  | 2=>anchorRowsTree8_10 n
  | 3=>anchorRowsTree8_11 n
  | 4=>anchorRowsTree8_12 n
  | 5=>anchorRowsTree8_13 n
  | 6=>anchorRowsTree8_14 n
  | _=>anchorRowsTree8_15 n
def anchorRowsTree64_2 (n:ℕ):ℕ:=
  match (n / 64) % 8 with
  | 0=>anchorRowsTree8_16 n
  | 1=>0
  | 2=>0
  | 3=>0
  | 4=>0
  | 5=>0
  | 6=>0
  | _=>0
def anchorRows (n:ℕ):ℕ:=
  match (n / 512) % 8 with
  | 0=>anchorRowsTree64_0 n
  | 1=>anchorRowsTree64_1 n
  | 2=>anchorRowsTree64_2 n
  | 3=>0
  | 4=>0
  | 5=>0
  | 6=>0
  | _=>0
def anchorCode (p:Vec):ℕ:=
  let row:=(p.2.1+16).toNat+33*(p.2.2+16).toNat
  ((anchorRows row) >>> (17*(p.1+20).toNat)) % 131072
def anchorDist (p:Vec) (s:Fin 48):ℕ:=
  let code:=anchorCode p
  (code >>> 9)+(((offsets (code % 512)) >>> (4*s.val)) % 16)
def distance (p:Vec) (s:Fin 48):ℕ:=
  let (b,c,_):=fold p
  c+anchorDist b s
end OpenMath.A299896.FastBarTable
namespace OpenMath.A299896.BarTable
open BarData
def offsets:Array ℕ:=
  #[0,0x443333555553335555522244444244424441333131302221,0x555666420206660042266642020531151135311424242333,
  0x555666420316661043266642020531252135311424242333,0x111000246460006624400024646135515531355242424333,
  0x111001246461006624400024646135515531355242424333,0x111010246460006624401024646135515531355242424333,
  0x111000246460106624400124646135515531355242424333,0x600533764642113011012111300465522112121453232433,
  0x653777531316661043246621100642252135121534242433,0x635777531316641021066643120642252115321534242433,
  0x655777531316661043266643120642252135321534242433,0x822766764645433011035411300665542114121554242433,
  0x822766764645533011035511300665542114121554242433,0x833777753536643021046621300664452115121554242433,
  0x833777764646643021046621300665552115121554242433,0x853777753536663043246621300664452135121554242433,
  0x835777753536643021066643320664452115321554242433,0x855777753536663043266643320664452135321554242433,
  0x511422677771006524301024635366615431354352424433,0x511422677771006624401024635366615531354352424433,
  0x511422677771006524301024646366615431355352424433,0x60112100133354476611210013211245562112324532343,
  0x563666420317771153346620011531262245112425342343,0x365466200117771153366642031511262245312425342343,
  0x565666420317771153366642031531262245312425342343,0x282345100136674476634510013411265564112425542343,
  0x282355100136674476635510013411265564112425542343,0x383466200137773375546620013511264465112425542343,
  0x583666420337773375546620013531264465112425542343,0x383466200137774476646620013511265565112425542343,
  0x385466200137773375566642033511264465312425542343,0x585666420337773375566642033531264465312425542343,
  0x151001235462247767700123546134536661345243524343,0x151001246462247767700123546135536661345243524343,
  0x151001235462247767700124646134536661355243524343,0x610534764753224122112111300465633222121454332443,
  0x160223211244355477611210013322346562112434532443,0x660534753664356376512210202464545462111454532443,
  0x660534764774356376512211302465645462121454532443,0x660534753664357477612210213464546562112454532443,
  0x662767531427672154335510000642363244111535342443,0x662767531427672154335511100642363244121535342443,
  0x663777531427772154346621100642363245121535342443,0x662767531427672154335510011642363244112535342443,
  0x663777531427772154346620011642363245112535342443,0x862767753647674154335510200664563244111555342443,
  0x831756764755444122124301300665653223121555342443,0x851756764755464144324301300665653243121555342443,
  0x861756764756574154324401300665663243121555342443,0x832766764755444122135411300665653224121555342443,
  0x862767753647674154335511300664563244121555342443,0x862767764757674154335511300665663244121555342443,
  0x863777753647774154346621300664563245121555342443,0x863777764757774154346621300665663245121555342443,
  0x682767531447674376535510002642365464111535542443,0x381445211246575477623400013522366563112535542443,
  0x581645431446575477623400013542366563112535542443,0x681756531446575477624400013642366563112535542443,
  0x682767531447674376535510013642365464112535542443,0x382445211246675477634510013522366564112535542443,
  0x682767531447675477635510013642366564112535542443,0x683777531447774376546620013642365465112535542443,
  0x683777531447775477646620013642366565112535542443,0x882767753667676376535510202664565464111555542443,
  0x871756764775466366524301302665655463121555542443,0x881756764776576376524401302665665463121555542443,
  0x882767764777676376535511302665665464121555542443,0x781645653666577477623400213564566563112555542443,
  0x881756753666577477624400213664566563112555542443,0x882767753667677477635510213664566564112555542443,
  0x221112357572117735500024646246626641355353524443,0x421312577772117735500024646266626641355353524443,
  0x521423677772117735501024646366626641355353524443,0x241112357572137757700024646246626661355353524443,
  0x441312577772137757700024646266626661355353524443,0x251112357573247767700124646246636661355353524443,
  0x536666431206640120177753131532151216422424253334,0x356466211006660142377753131512151236422424253334,
  0x556666431206660142377753131532151236422424253334,0x115010246350105623442267777135414533666242435334,
  0x115010246460105623442267777135514533666242435334,0x115010246350106624442267777135415533666242435334,
  0x115010246460106624442267777135515533666242435334,0x6121113001210310153376464212121214655323245334,
  0x338466213006640320177775353512151216644424255334,0x538666433206640320177775353532151216644424255334,
  0x358466213006660342377775353512151236644424255334,0x558666433206660342377775353532151236644424255334,
  0x228354113004530310176676464412141216655424255334,0x228355113005530310176676464412141216655424255334,
  0x338466213006640320177776464512151216655424255334,0x601543775642113011023222411466522113232453243434,
  0x626776542315530010077654231643241116432534253434,0x626776542315531011077654231643242116432534253434,
  0x636777542316641021077754231643252116432534253434,0x626776542315530110177654231643241216432534253434,
  0x636777542316640120177754231643251216432534253434,0x813765775644323001045422411666532115232554253434,
  0x823766775645433011045422411666542115232554253434,0x815765775644323001065444431666532115432554253434,
  0x816765764534422000076554431665431116432554253434,0x826776764535532010077654431665441116432554253434,
  0x816765775644423001076554431666532116432554253434,0x826776764535533011077654431665442116432554253434,
  0x826776775645433011076554431666542116432554253434,0x826776775645533011077654431666542116432554253434,
  0x836777764536643021077754431665452116432554253434,0x836777764646643021077754431665552116432554253434,
  0x836777775646643021077754431666552116432554253434,0x212121357570006624412135757246615532466352435434,
  0x412321577770006624412135757266615532466352435434,0x512432677771006624412135757366615532466352435434,
  0x214121357570006624432157777246615532666352435434,0x414321577770006624432157777266615532666352435434,
  0x514432677771006624432157777366615532666352435434,0x215121357570106624443267777246615533666352435434,
  0x106232224111210310154377564323221214665433245434,0x606543777642213201054376653466522114654453245434,
  0x706654777643213211054376653566522114654453245434,0x606543766532212310154377764465421214665453245434,
  0x628776544315530210077676453643241116654534255434,0x628776544315530310177676453643241216654534255434,
  0x638777544316640320177776453643251216654534255434,0x318454224113420300176577564523231216665534255434,
  0x518654444313420300176577564543231216665534255434,0x618765544314420300176577564643231216665534255434,
  0x328454224114530310176677564523241216665534255434,0x628776544315530310177677564643241216665534255434,
  0x638777544316640320177777564643251216665534255434,0x817765777644323201065466653666532115654554255434,
  0x818765766534422200076576653665431116654554255434,0x828776766535532210077676653665441116654554255434,
  0x818765777644423201076576653666532116654554255434,0x828776777645433211076576653666542116654554255434,
  0x828776777645533211077676653666542116654554255434,0x718654666533422300176577764565431216665554255434,
  0x818765766534422300176577764665431216665554255434,0x828776766535532310177677764665441216665554255434,
  0x61112100133454576722321124211245663223324543344,0x266355100006771253476753142411162346423425353344,
  0x266355111006771253476753142412162346423425353344,0x366466211007771253477753142512162346423425353344,
  0x266355100116771253476753142411262346423425353344,0x366466200117771253477753142511262346423425353344,
  0x183234000135674576744521124311265665223425553344,0x283345100136674576744521124411265665223425553344,
  0x185234000135674576764543144311265665423425553344,0x186244000025673475675653144311164566423425553344,
  0x286355100026773475676753144411164566423425553344,0x286355100136773475676753144411264566423425553344,
  0x386466200137773475677753144511264566423425553344,0x386466200137774476677753144511265566423425553344,
  0x186244000135674576775653144311265666423425553344,0x286345100136774576775653144411265666423425553344,
  0x286355100136774576776753144411265666423425553344,0x386466200137774576777753144511265666423425553344,
  0x122000246461217735511235757135526642466243535344,0x142000246461237757711235757135526662466243535344,
  0x152001246462347767711235757135536662466243535344,0x124000246461217735531257777135526642666243535344,
  0x144000246461237757731257777135526662666243535344,0x154001246462347767731257777135536662666243535344,
  0x125010246461217735542367777135526643666243535344,0x16121113002321421253476475212132324656324345344,
  0x66122002133454776753475366211245664645324545344,0x76123102134564776753475366211255664645324545344,
  0x66122113023453675653476477212144564656324545344,0x268355102006771453476775364411162346645425355344,
  0x268355113006771453476775364412162346645425355344,0x368466213007771453477775364512162346645425355344,
  0x138243013004541421275676475312152326656425355344,0x238354113004541421276676475412152326656425355344,
  0x158243013004561443475676475312152346656425355344,0x168244013005671453475676475312162346656425355344,
  0x268355113006771453476776475412162346656425355344,0x368466213007771453477776475512162346656425355344,
  0x187234002135674776764565366311265665645425555344,0x188244002025673675675675366311164566645425555344,
  0x288355102026773675676775366411164566645425555344,0x188244002135674776775675366311265666645425555344,
  0x288345102136774776775675366411265666645425555344,0x288355102136774776776775366411265666645425555344,
  0x178243013024563665675676477312154566656425555344,0x188244013025673675675676477312164566656425555344,
  0x288355113026773675676776477412164566656425555344,0x600533786862115213212113522477724322243463333544,
  0x620533786882117435412113524477726542243463533544,0x620533786882117535512113524477726642243463533544,
  0x602533788862115413212135744477724322465463335544,0x602533788862115413212135755477724322466463335544,
  0x60112122353356678811212235223447772234334633454,0x260112344573358678811212435245647772234354633454,
  0x260112355573358678811212435246647772234354633454,0x62112124353356878811234457223447772456334635454,
  0x62112124353356878811235557223447772466334635454,0x720645875864335233213212411576744332232464433554,
  0x610534786863225223212113522477734332243464433554,0x720645886864335233213213522577744332243464433554,
  0x270334322355466588712311124433457672223444633554,0x160223222354356678811212235333447772234444633554,
  0x270334322355466688812312235433457772234444633554,0x740645875884337455413212413576746552232464633554,
  0x760645875884357477613212413576746572232464633554,0x770645875885467487613312413576756572232464633554,
  0x470334544575468588712311324455657672223464633554,0x670534764775468588712311324475657672223464633554,
  0x770645864775468588713311324575657672223464633554,0x660534775884358578712212424476747672233464633554,
  0x760645875884358578713212424576747672233464633554,0x670534775885468588712312424476757672233464633554,
  0x630534786883227445412113524477736552243464633554,0x740645886884337455413213524577746552243464633554,
  0x360223444574358678811212435355647772234464633554,0x470334544575468688812312435455657772234464633554,
  0x530423686883228646611113535377737752244464633554,0x630534786883228646612113535477737752244464633554,
  0x350223466683248668811113535357737772244464633554,0x550423686883248668811113535377737772244464633554,
  0x360223466684358678811213535357747772244464633554,0x660534786884358678812213535477747772244464633554,
  0x760645886884358678813213535577747772244464633554,0x670534786885468688812313535477757772244464633554,
  0x6121135221212512353378686224323424777333346445,0x206121357441214512353378886246523424777353346445,
  0x206121357551214512353378886246623424777353346445,0x26121135241214734553378688224325644777333546445,
  0x26121135241215735553378688224326644777333546445,0x601543786862115213223223522477724323343463344545,
  0x702654886753214112134333522577623224343463344545,0x702654886863215213234333522577724324343463344545,
  0x207343335222311411265488675434322325776443346545,0x106232235221212512354378686334323424777443346545,
  0x207343335222312512365488686434323425777443346545,0x603543788862115413223245744477724323565463346545,
  0x704654888753214312134355744577623224565463346545,0x704654888863215413234355744577724324565463346545,
  0x706654888753214312154377764577623224765463346545,0x707654888753314312165487764577623225765463346545,
  0x606543788752214412254378875477623324776463346545,0x706654888753214412254378875577623324776463346545,
  0x706654888863215413254378875577724324776463346545,0x407343557442313411265488875456522325776463346545,
  0x607543777642313411265488875476522325776463346545,0x707654877643313411265488875576522325776463346545,
  0x607543788752314412265488875477623325776463346545,0x503432688861115513323246866377724423577463346545,
  0x603543788862115513323246866477724423577463346545,0x305232468661115513343268886357724423777463346545,
  0x505432688861115513343268886377724423777463346545,0x306232457441214512354378886356523424777463346545,
  0x306232468661215513354378886357724424777463346545,0x606543788862215513354378886477724424777463346545,
  0x407343557442314512365488886456523425777463346545,0x607543788862315513365488886477724425777463346545,
  0x61112122353456678822322235223447773334334644455,0x72123111244565687833432235222356774334334644455,
  0x72123122354566688833432235223457774334334644455,0x27132124113432532364587586223243435767334446455,
  0x16121135222322522353478686224333434777334446455,0x27132135223432532364588686224343435777334446455,
  0x63112124353456878822344457223447773556334646455,0x74123113244565887833454457222356774556334646455,
  0x74123124354566888833454457223457774556334646455,0x76123113244565887853476477222356774756334646455,
  0x77133113244565887864586477222356775756334646455,0x66122124243455877853477588223346774767334646455,
  0x76123124244565887853477588223356774767334646455,0x76123124354566888853477588223457774767334646455,
  0x47132124133434754564587588223245655767334646455,0x67132124133454776764587588223245675767334646455,
  0x77133124134564786764587588223255675767334646455,0x67132124243455877864587588223346775767334646455,
  0x53111135352346868822346668224437773577334646455,0x63112135353456878822346668224447773577334646455,
  0x35111135352326846642368688224437753777334646455,0x55111135352346868842368688224437773777334646455,
  0x36121135242324744553478688224335654777334646455,0x36121135352326846653478688224437754777334646455,
  0x66122135353456878853478688224447774777334646455,0x47132135243434754564588688224345655777334646455,
  0x67132135353456878864588688224447775777334646455]
def anchorCode (p:Vec):ℕ:=FastBarTable.anchorCode p
def anchorDist (p:Vec) (s:Fin 48):ℕ:=
  let code:=anchorCode p
  (code >>> 9)+(((offsets[code % 512]?.getD 0) >>> (4*s.val)) % 16)
def distance (p:Vec) (s:Fin 48):ℕ:=
  let (b,c,_):=fold p
  c+anchorDist b s
end OpenMath.A299896.BarTable
namespace OpenMath.A299896.BarData
theorem shiftCount_eq_excess (u:ℤ):shiftCount u=⌈(u:ℚ) / 4⌉₊ - 2:=by
  have lo:4*((u+3)/4 - 1) < u:=by omega
  have hi:u ≤ 4*((u+3)/4):=by omega
  have lo':(4:ℚ)*(((u+3)/4:ℤ) - 1:ℚ) < u:=by exact_mod_cast lo
  have hi':(u:ℚ) ≤ 4*(((u+3)/4:ℤ):ℚ):=by exact_mod_cast hi
  have hc:⌈(u:ℚ)/4⌉=(u+3)/4:=Int.ceil_eq_iff.mpr ⟨by linarith,by linarith⟩
  rw [← Int.ceil_toNat,hc]
  unfold shiftCount
  omega
theorem shiftVector_eq_smul (p:Vec) (n:ℕ):shiftVector p n=n • p:=by
  ext <;> simp [shiftVector,nsmul_eq_mul]
private theorem sum_on_chart {A:Type*} [AddCommMonoid A]
    (c:Fin 128) (f:Fin 66 → A) (inj:Function.Injective (activeRay c))
    (off:∀ i,(∀ j,activeRay c j ≠ i) → f i=0) :
    ∑ i,f i=f (activeRay c 0)+f (activeRay c 1)+f (activeRay c 2):=by
  let e:Fin 3 ↪ Fin 66:=⟨activeRay c,inj⟩
  calc
    ∑ i,f i=∑ i ∈ Finset.univ.map e,f i:=by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ hi
      apply off i
      rintro j rfl
      exact hi (Finset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩)
    _=∑ j:Fin 3,f (activeRay c j):=Finset.sum_map _ _ _
    _=_:=Fin.sum_univ_three _
structure ChartModel (F:RationalFan (Fin 66) (Fin 128) Vec):Prop where
  ray_eq:∀ i,F.ray i=ray i
  inj:∀ c,Function.Injective (activeRay c)
  chosen:∀ p,hasPoint (chart p) p=true
  on_row:∀ c p,hasPoint c p=true → ∀ j,
    F.coord p (activeRay c j)=(dot (row4 c j) p:ℚ) / 4
  off_row:∀ c p,hasPoint c p=true → ∀ i,
    (∀ j,activeRay c j ≠ i) → F.coord p i=0
namespace ChartModel
variable {F:RationalFan (Fin 66) (Fin 128) Vec} (M:ChartModel F)
include M
theorem on_excess {c:Fin 128} {p:Vec} (hc:hasPoint c p=true) (j:Fin 3) :
    F.excess 2 p (activeRay c j)=shiftCount (dot (row4 c j) p):=by
  rw [RationalFan.excess,M.on_row _ _ hc,shiftCount_eq_excess]
theorem off_excess {c:Fin 128} {p:Vec} (hc:hasPoint c p=true) (i:Fin 66)
    (hi:∀ j,activeRay c j ≠ i):F.excess 2 p i=0:=by
  simp [RationalFan.excess,M.off_row _ _ hc _ hi]
theorem anchor_eq_foldIn {c:Fin 128} {p:Vec} (hc:hasPoint c p=true) :
    F.anchor 2 p=(foldIn c p).1:=by
  unfold RationalFan.anchor
  rw [sum_on_chart c _ (M.inj _) (fun i hi=>by rw [M.off_excess hc i hi,zero_smul])]
  simp only [foldIn,M.on_excess hc,M.ray_eq,shiftVector_eq_smul]
  abel
theorem cost_eq_foldIn {c:Fin 128} {p:Vec} (hc:hasPoint c p=true) :
    (∑ i,F.excess 2 p i*length i)=(foldIn c p).2.1:=by
  rw [sum_on_chart c _ (M.inj _) (fun i hi=>by rw [M.off_excess hc i hi,zero_mul])]
  simp only [foldIn,M.on_excess hc]
set_option maxRecDepth 8192 in
theorem core_iff_foldIn {c:Fin 128} {p:Vec} (hc:hasPoint c p=true) :
    F.core 2 (fun i=>variation i) p ↔ (foldIn c p).2.2=true:=by
  have eq (j:Fin 3):F.coord p (activeRay c j) ≤ 2+(1:ℚ)+(variation (activeRay c j):ℕ) ↔
      dot (row4 c j) p ≤ 4*(3+(variation (activeRay c j):ℤ)):=by
    rw [M.on_row c p hc j,show (2:ℚ)+1=3 by norm_num]
    rw [div_le_iff₀ (by norm_num:(0:ℚ) < 4),mul_comm (3+_:ℚ)]
    norm_cast
  simp only [foldIn,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · intro h
    exact ⟨⟨(eq 0).mp (h _),(eq 1).mp (h _)⟩,(eq 2).mp (h _)⟩
  · rintro ⟨⟨h0,h1⟩,h2⟩ i
    by_cases h:∃ j,activeRay c j=i
    · obtain ⟨j,rfl⟩:=h
      apply (eq j).mpr
      fin_cases j <;> assumption
    · push Not at h
      rw [M.off_row c p hc i h]
      positivity
theorem anchor_eq_fold (p:Vec):F.anchor 2 p=(fold p).1:=
  M.anchor_eq_foldIn (M.chosen p)
theorem cost_eq_fold (p:Vec):(∑ i,F.excess 2 p i*length i)=(fold p).2.1:=
  M.cost_eq_foldIn (M.chosen p)
theorem core_iff_fold (p:Vec):F.core 2 (fun i=>variation i) p ↔ (fold p).2.2=true:=
  M.core_iff_foldIn (M.chosen p)
theorem fold_eq_foldIn {c:Fin 128} {p:Vec} (hc:hasPoint c p=true) :
    fold p=foldIn c p:=by
  apply Prod.ext
  · exact (M.anchor_eq_fold p).symm.trans (M.anchor_eq_foldIn hc)
  · apply Prod.ext
    · exact (M.cost_eq_fold p).symm.trans (M.cost_eq_foldIn hc)
    · exact Bool.eq_iff_iff.mpr ((M.core_iff_fold p).symm.trans (M.core_iff_foldIn hc))
theorem value_eq_distance (p:Vec) (s:Fin 48) :
    F.value 2 length (fun t q=>BarTable.anchorDist q t) s p=BarTable.distance p s:=by
  simp only [RationalFan.value,M.anchor_eq_fold,M.cost_eq_fold,BarTable.distance]
  exact add_comm _ _
end ChartModel
end OpenMath.A299896.BarData
namespace OpenMath.A299896.BarHistogram
open OMA.S_oeis_a299896 BarData GeneratingFunction RationalFan
set_option maxRecDepth 16384 in
def freeRays (c:Fin 128) (p:Vec):List (Fin 66):=
  (((List.finRange 3).filter (fun j=>decide (4 < dot (row4 c j) p))).map
    (activeRay c)).insertionSort (fun i j=>BarData.length i ≤ BarData.length j)
variable {F:RationalFan (Fin 66) (Fin 128) Vec} (M:ChartModel F)
include M
set_option maxRecDepth 16384 in
theorem freeRays_nodup (c:Fin 128) (p:Vec):(freeRays c p).Nodup:=
  (List.perm_insertionSort _ _).nodup_iff.mpr (((List.nodup_finRange 3).filter _).map (M.inj c))
set_option maxRecDepth 16384 in
theorem mem_freeRays (c:Fin 128) (p:Vec) (hc:hasPoint c p=true) (i:Fin 66) :
    i ∈ freeRays c p ↔ 1 < F.coord p i:=by
  unfold freeRays
  rw [(List.perm_insertionSort _ _).mem_iff]
  simp only [List.mem_map,List.mem_filter,List.mem_finRange,true_and,decide_eq_true_eq]
  constructor
  · rintro ⟨j,hj,rfl⟩
    rw [M.on_row c p hc j,lt_div_iff₀ (by norm_num:(0:ℚ) < 4),one_mul]
    exact_mod_cast hj
  · intro hi
    by_contra! h
    have off:∀ j,activeRay c j ≠ i:=by
      intro j he
      subst i
      rw [M.on_row c p hc j,lt_div_iff₀ (by norm_num:(0:ℚ) < 4),one_mul] at hi
      exact h j (by exact_mod_cast hi) rfl
    rw [M.off_row c p hc i off] at hi
    norm_num at hi
set_option maxRecDepth 16384 in
noncomputable def axes (a:F.AnchorCell) (c:Fin 128) (hc:hasPoint c a.val=true)
    (ds:List ℕ) (h:(freeRays c a.val).map BarData.length=ds) :
    Fin ds.length ≃ F.Free a:=
  (finCongr (by simp [← h])).trans <|
    (List.Nodup.getEquiv _ (freeRays_nodup M c a.val)).trans <|
      Equiv.subtypeEquivRight (mem_freeRays M c a.val hc)
set_option maxRecDepth 16384 in
theorem axes_cost (a:F.AnchorCell) (c:Fin 128) (hc:hasPoint c a.val=true)
    (ds:List ℕ) (h:(freeRays c a.val).map BarData.length=ds) (j:Fin ds.length) :
    BarData.length (axes M a c hc ds h j).val=ds.get j:=by
  subst ds
  change BarData.length ((freeRays c a.val)[j.val]'_)=_
  simp
set_option maxRecDepth 16384 in
theorem recurrence [Fintype F.AnchorCell] (cone:F.AnchorCell → Fin 128)
    (valid:∀ a,hasPoint (cone a) a.val=true)
    (label:F.AnchorCell → Fin histogramGroups.length)
    (hweights:∀ a,(freeRays (cone a) a.val).map BarData.length =
      (histogramGroups.get (label a)).1)
    (counts:∀ j d,(histogramGroups.get j).2.getD d 0 =
      ↑(Finset.univ.filter fun a:Fin 48 × F.AnchorCell=>
        label a.2=j ∧ BarTable.anchorDist a.2.val a.1=d).card)
    (dist:∀ x:Vertex,bar.edist origin x=↑(BarTable.distance x.2 x.1)) :
    ∀ n:ℕ,(∑ j ∈ Finset.range (n+1),denominator.getD j 0*(coordination (n-j):ℤ)) =
      numerator.getD n 0:=by
  let ds (a:Fin 48 × F.AnchorCell):=(histogramGroups.get (label a.2)).1
  let ax (a:Fin 48 × F.AnchorCell):=axes M a.2 (cone a.2) (valid a.2) (ds a) (hweights a.2)
  apply ChartAssembly.recurrence_of_distance_charts (fun a:Fin 48 × F.AnchorCell=>label a.2)
    (fun a=>BarTable.anchorDist a.2.val a.1) (F.labeled ds ax) _ counts
  intro x
  rw [dist,← M.value_eq_distance]
  exact congrArg (fun n:ℕ=>(n:ℕ∞)) (F.value_eq_weight BarData.length
    (fun s p=>BarTable.anchorDist p s) ds ax
    (fun a j=>axes_cost M a.2 _ (valid a.2) _ (hweights a.2) j) x)
end OpenMath.A299896.BarHistogram
namespace OpenMath.A299896.BarHistogram
open BarData RationalFan
set_option maxRecDepth 16384 in
abbrev Digits:=Fin 9 × Fin 9 × Fin 9
set_option maxRecDepth 16384 in
abbrev Code:=Fin 128 × Digits
set_option maxRecDepth 16384 in
def numerator (c:Fin 128) (d:Digits):Vec:=
  (d.1.val:ℤ) • ray (activeRay c 0)+(d.2.1.val:ℤ) • ray (activeRay c 1) +
  (d.2.2.val:ℤ) • ray (activeRay c 2)
set_option maxRecDepth 16384 in
def decode (u:Code):Vec:=
  let v:=numerator u.1 u.2
  (v.1 / 4,v.2.1 / 4,v.2.2 / 4)
set_option maxRecDepth 16384 in
def correct (select:Vec → Fin 128) (u:Code):Bool:=
  let p:=decode u
  decide (dot (row4 u.1 0) p=u.2.1.val ∧
    dot (row4 u.1 1) p=u.2.2.1.val ∧ dot (row4 u.1 2) p=u.2.2.2.val ∧ select p=u.1)
set_option maxRecDepth 16384 in
abbrev Valid (select:Vec → Fin 128):={u:Code // correct select u=true}
variable {F:RationalFan (Fin 66) (Fin 128) Vec} (M:ChartModel F)
variable (select:Vec → Fin 128) (covers:∀ p,hasPoint (select p) p=true)
variable (recon:∀ (c:Fin 128) (p:Vec),
  (4:ℤ) • p=dot (row4 c 0) p • ray (activeRay c 0) +
    dot (row4 c 1) p • ray (activeRay c 1)+dot (row4 c 2) p • ray (activeRay c 2))
include M covers in
set_option maxRecDepth 16384 in
theorem row_bounds (a:F.AnchorCell) (j:Fin 3) :
    0 ≤ dot (row4 (select a.val) j) a.val ∧ dot (row4 (select a.val) j) a.val < 9:=by
  let v:=dot (row4 (select a.val) j) a.val
  have lo:0 ≤ F.coord a.val (activeRay (select a.val) j):=F.covers _ _
  have hi:=a.property (activeRay (select a.val) j)
  rw [M.on_row _ _ (covers _) j] at lo hi
  change 0 ≤ (v:ℚ) / 4 at lo
  change (v:ℚ) / 4 ≤ 2 at hi
  have low:(0:ℚ) ≤ v:=by linarith
  have high:(v:ℚ) ≤ 8:=by linarith
  have high':v ≤ 8:=by exact_mod_cast high
  exact ⟨by exact_mod_cast low,by change v < 9; omega⟩
set_option maxRecDepth 16384 in
def digit (a:F.AnchorCell) (j:Fin 3):Fin 9:=
  ⟨(dot (row4 (select a.val) j) a.val).toNat,by
    have h:=row_bounds M select covers a j
    omega⟩
set_option maxRecDepth 16384 in
@[simp] theorem digit_int (a:F.AnchorCell) (j:Fin 3) :
    ((digit M select covers a j).val:ℤ)=dot (row4 (select a.val) j) a.val:=
  Int.toNat_of_nonneg (row_bounds M select covers a j).1
set_option maxRecDepth 16384 in
def encode (a:F.AnchorCell):Code:=
  (select a.val,digit M select covers a 0,digit M select covers a 1,digit M select covers a 2)
include recon in
set_option maxRecDepth 16384 in
theorem decode_encode (a:F.AnchorCell):decode (encode M select covers a)=a.val:=by
  unfold decode
  have hn:numerator (encode M select covers a).1 (encode M select covers a).2=(4:ℤ) • a.val:=by
    simp only [numerator,encode,digit_int]
    exact (recon (select a.val) a.val).symm
  rw [hn]
  rcases a with ⟨⟨x,y,z⟩,ha⟩
  simp
include recon in
set_option maxRecDepth 16384 in
theorem correct_encode (a:F.AnchorCell):correct select (encode M select covers a)=true:=by
  unfold correct
  rw [decode_encode M select covers recon]
  simp [encode,digit_int]
set_option maxRecDepth 16384 in
theorem correct_iff (u:Code):correct select u=true ↔
    dot (row4 u.1 0) (decode u)=u.2.1.val ∧
    dot (row4 u.1 1) (decode u)=u.2.2.1.val ∧
    dot (row4 u.1 2) (decode u)=u.2.2.2.val ∧ select (decode u)=u.1:=by simp [correct]
include M covers in
set_option maxRecDepth 16384 in
theorem decode_bounds (u:Valid select):∀ i,F.coord (decode u.val) i ≤ 2:=by
  obtain ⟨h0,h1,h2,hs⟩:=(correct_iff select u.val).mp u.property
  have hc:=covers (decode u.val)
  rw [hs] at hc
  intro i
  by_cases h:∃ j,activeRay u.val.1 j=i
  · obtain ⟨j,rfl⟩:=h
    rw [M.on_row _ _ hc j,div_le_iff₀ (by norm_num:(0:ℚ) < 4)]
    have hb:dot (row4 u.val.1 j) (decode u.val) ≤ 8:=by
      fin_cases j
      · change dot (row4 u.val.1 0) (decode u.val) ≤ 8
        rw [h0]; exact_mod_cast (Nat.le_of_lt_succ u.val.2.1.isLt)
      · change dot (row4 u.val.1 1) (decode u.val) ≤ 8
        rw [h1]; exact_mod_cast (Nat.le_of_lt_succ u.val.2.2.1.isLt)
      · change dot (row4 u.val.1 2) (decode u.val) ≤ 8
        rw [h2]; exact_mod_cast (Nat.le_of_lt_succ u.val.2.2.2.isLt)
    norm_num
    exact_mod_cast hb
  · push Not at h
    rw [M.off_row _ _ hc i h]
    norm_num
set_option maxRecDepth 16384 in
def anchorCodes:F.AnchorCell ≃ Valid select where
  toFun a:=⟨encode M select covers a,correct_encode M select covers recon a⟩
  invFun u:=⟨decode u.val,decode_bounds M select covers u⟩
  left_inv a:=Subtype.ext (decode_encode M select covers recon a)
  right_inv u:=by
    apply Subtype.ext
    obtain ⟨h0,h1,h2,hs⟩:=(correct_iff select u.val).mp u.property
    simp only [encode,digit]
    apply Prod.ext hs
    apply Prod.ext
    · apply Fin.ext; simp [hs,h0]
    apply Prod.ext
    · apply Fin.ext; simp [hs,h1]
    · apply Fin.ext; simp [hs,h2]
end OpenMath.A299896.BarHistogram
namespace OpenMath.A299896.BarData
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem facet_data:∀ (c:Fin 128) (j:Fin 3),
    let w:=facet c j
    0 < w.2.1 ∧ 0 < w.2.2 ∧
    shiftVector (support c - support w.1) w.2.2 =
      shiftVector (row4 c j) w.2.1:=by decide +kernel
theorem dot_shift (a p:Vec) (n:ℕ) :
    dot (shiftVector a n) p=(n:ℤ)*dot a p:=by
  simp only [dot,shiftVector]
  ring
theorem dot_subtract (a b p:Vec):dot (a-b) p=dot a p - dot b p:=by
  rcases a with ⟨a₁,a₂,a₃⟩
  rcases b with ⟨b₁,b₂,b₃⟩
  simp [dot]
  ring
theorem exists_cone (p:Vec):∃ c:Fin 128,∀ j:Fin 3,0 ≤ dot (row4 c j) p:=by
  obtain ⟨c,_,hc⟩:=Finset.exists_max_image (Finset.univ:Finset (Fin 128))
    (fun i=>dot (support i) p) Finset.univ_nonempty
  refine ⟨c,fun j=>?_⟩
  obtain ⟨hn,hd,hEq⟩:=facet_data c j
  have he:=congrArg (fun v=>dot v p) hEq
  simp only [dot_shift,dot_subtract] at he
  have hmax:=hc (facet c j).1 (Finset.mem_univ _)
  have hnn:0 ≤ ((facet c j).2.2:ℤ) *
      (dot (support c) p - dot (support (facet c j).1) p):=
    mul_nonneg (by positivity) (by omega)
  rw [he] at hnn
  exact nonneg_of_mul_nonneg_right hnn (by exact_mod_cast hn)
set_option maxRecDepth 65536 in
theorem hasPoint_iff (c:Fin 128) (p:Vec) :
    hasPoint c p=true ↔ ∀ j:Fin 3,0 ≤ dot (row4 c j) p:=by
  simp only [hasPoint,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨h0,h1⟩,h2⟩ j
    fin_cases j <;> assumption
  · intro h
    exact ⟨⟨h 0,h 1⟩,h 2⟩
set_option maxRecDepth 65536 in
theorem chart_covers (p:Vec) (j:Fin 3):0 ≤ dot (row4 (chart p) j) p:=by
  obtain ⟨c,hc⟩:=exists_cone p
  suffices hasPoint (chart p) p=true from (hasPoint_iff _ _).mp this j
  unfold chart
  generalize he:(List.finRange 128).find? (fun c=>hasPoint c p)=candidate
  cases candidate with
  | none=>
    exact False.elim ((List.find?_eq_none.mp he c (by simp)) ((hasPoint_iff c p).mpr hc))
  | some c=>
    change hasPoint c p=true
    exact List.find?_some (p:=fun i=>hasPoint i p) he
end OpenMath.A299896.BarData
namespace OpenMath.A299896.BarData
def extRow4 (c:Fin 128) (i:Fin 66):Vec:=
  if activeRay c 0=i then row4 c 0 else
  if activeRay c 1=i then row4 c 1 else
  if activeRay c 2=i then row4 c 2 else 0
def linearRow (v:Vec):Vec →+ ℚ where
  toFun p:=(dot v p:ℚ) / 4
  map_zero':=by simp [dot]
  map_add':=by
    intro a b
    simp [dot]
    ring
set_option maxRecDepth 65536 in
private theorem incidence_data:∀ (c:Fin 128) (a b:Fin 3),
    (activeRay c a=activeRay c b ↔ a=b) ∧
    extRow4 c (activeRay c a)=row4 c a ∧
    dot (row4 c a) (ray (activeRay c b))=(if a=b then 4 else 0):=by decide +kernel
theorem ext_on (c:Fin 128) (j:Fin 3):extRow4 c (activeRay c j)=row4 c j:=
  (incidence_data c j j).2.1
theorem activeRay_injective (c:Fin 128):Function.Injective (activeRay c):=
  fun _ _ h=>(incidence_data c _ _).1.mp h
def rayEmbedding (c:Fin 128):Fin 3 ↪ Fin 66:=⟨activeRay c,activeRay_injective c⟩
def raySet (c:Fin 128):Finset (Fin 66):=Finset.univ.map (rayEmbedding c)
theorem mem_raySet {c:Fin 128} {i:Fin 66}:i ∈ raySet c ↔ ∃ j,activeRay c j=i:=by
  simp [raySet,rayEmbedding]
theorem ext_off (c:Fin 128) (i:Fin 66) (h:∀ j,activeRay c j ≠ i):extRow4 c i=0:=by
  simp [extRow4,h]
theorem rows_nonneg {c:Fin 128} {p:Vec} (hh:hasPoint c p=true) (i:Fin 66) :
    0 ≤ linearRow (extRow4 c i) p:=by
  change 0 ≤ (dot (extRow4 c i) p:ℚ) / 4
  by_cases hi:∃ j,activeRay c j=i
  · obtain ⟨j,rfl⟩:=hi
    rw [(incidence_data c j j).2.1]
    exact div_nonneg (by exact_mod_cast (hasPoint_iff c p).mp hh j) (by norm_num)
  · push Not at hi
    simp [ext_off c i hi,dot]
def rows:ConeRows (Fin 66) (Fin 128) Vec where
  ray:=ray
  active:=raySet
  row c i:=linearRow (extRow4 c i)
  inactive c i hi:=by
    have h:=mt mem_raySet.mpr hi
    push Not at h
    ext p
    change (dot (extRow4 c i) p:ℚ) / 4=0
    simp [ext_off c i h,dot]
  dual c b hb i:=by
    obtain ⟨j,rfl⟩:=mem_raySet.mp hb
    change (dot (extRow4 c i) (ray (activeRay c j)):ℚ) / 4=_
    by_cases hi:∃ k,activeRay c k=i
    · obtain ⟨k,rfl⟩:=hi
      rw [(incidence_data c k k).2.1,(incidence_data c k j).2.2]
      simp only [(incidence_data c j k).1]
      by_cases hkj:k=j
      · subst k; norm_num
      · rw [if_neg hkj,if_neg (Ne.symm hkj)]; norm_num
    · push Not at hi
      simp [hi,ext_off c i hi,dot]
  chart:=chart
  covers p i:=rows_nonneg ((hasPoint_iff _ _).mpr (chart_covers p)) i
def entryZ (k:Fin 3) (p:Vec):ℤ:=pick p k
private theorem entry_cast (k:Fin 3) (p:Vec):(entryZ k p:ℚ)=ConeRows.entry k p:=by
  fin_cases k <;> rfl
set_option maxRecDepth 65536 in
private theorem inverse_integral:∀ (c:Fin 128) (a k:Fin 3),
    let term:=fun j=>dot (row4 c j) (ConeRows.axis a)*entryZ k (ray (activeRay c j))
    4*entryZ k (ConeRows.axis a)=term 0+term 1+term 2:=by decide +kernel
theorem expands:rows.RowExpansion:=by
  apply rows.rowExpansion_of_inverse
  intro c a k
  change ConeRows.entry k (ConeRows.axis a)=∑ j ∈ Finset.univ.map (rayEmbedding c),
    ((dot (extRow4 c j) (ConeRows.axis a):ℚ) / 4)*ConeRows.entry k (ray j)
  rw [Finset.sum_map,Fin.sum_univ_three]
  simp only [rayEmbedding,Function.Embedding.coeFn_mk,ext_on,← entry_cast]
  have h:=inverse_integral c a k
  dsimp only at h
  have e:=congrArg (fun t:ℤ=>(t:ℚ)) h
  push_cast at e
  linarith
private theorem reconstruct_axis:∀ (c:Fin 128) (j:Fin 3),
    let p:=ConeRows.axis j
    (4:ℤ) • p=(dot (row4 c 0) p) • ray (activeRay c 0) +
      (dot (row4 c 1) p) • ray (activeRay c 1) +
      (dot (row4 c 2) p) • ray (activeRay c 2):=by decide +kernel
private theorem reconstruct_of_axes (u v w a b d:Vec)
    (basis:∀ j,let p:=ConeRows.axis j
      (4:ℤ) • p=dot u p • a+dot v p • b+dot w p • d) (p:Vec) :
    (4:ℤ) • p=dot u p • a+dot v p • b+dot w p • d:=by
  let f:Vec →+ Vec:={
    toFun:=fun q=>dot u q • a+dot v q • b+dot w q • d
    map_zero':=by simp [dot]
    map_add':=by
      intro x y
      have hd (t:Vec):dot t (x+y)=dot t x+dot t y:=by simp [dot]; ring
      simp only [hd,add_smul]
      abel }
  change (4:ℤ) • p=f p
  have hb (j:Fin 3):f (ConeRows.axis j)=(4:ℤ) • ConeRows.axis j:=(basis j).symm
  have he:p=p.1 • ConeRows.axis 0+p.2.1 • ConeRows.axis 1+p.2.2 • ConeRows.axis 2:=by
    ext <;> simp [ConeRows.axis]
  calc
    (4:ℤ) • p=(4:ℤ) • (p.1 • ConeRows.axis 0+p.2.1 • ConeRows.axis 1+p.2.2 • ConeRows.axis 2):=
      congrArg (fun v:Vec=>(4:ℤ) • v) he
    _=f (p.1 • ConeRows.axis 0+p.2.1 • ConeRows.axis 1+p.2.2 • ConeRows.axis 2):=by
      simp only [map_add,map_zsmul,hb,smul_add]
      rw [smul_comm (4:ℤ) p.1,smul_comm (4:ℤ) p.2.1,smul_comm (4:ℤ) p.2.2]
    _=f p:=congrArg f he.symm
theorem reconstruct (c:Fin 128) (p:Vec) :
    (4:ℤ) • p=(dot (row4 c 0) p) • ray (activeRay c 0) +
      (dot (row4 c 1) p) • ray (activeRay c 1) +
      (dot (row4 c 2) p) • ray (activeRay c 2):=
  reconstruct_of_axes _ _ _ _ _ _ (reconstruct_axis c) p
end OpenMath.A299896.BarData
namespace OpenMath.A299896.FastChart
open BarData
set_option maxRecDepth 12000 in
def locate (p:Vec):Fin 128:=
  (if 0 ≤ dot (-1,0,0) p then (if 0 ≤ dot (0,-1,1) p then (if 0 ≤ dot (0,-1,0) p then (if 0 ≤ dot (-1,0,-1) p then (if 0 ≤ dot (0,0,-1) p then (if 0 ≤ dot (-1,1,1) p then 70 else (if 0 ≤ dot (-1,-1,3) p then (if 0 ≤ dot (-1,1,-3) p then 47 else 78) else 46)) else (if 0 ≤ dot (-1,1,0) p then (if 0 ≤ dot (-1,-1,-2) p then (if 0 ≤ dot (-1,1,-2) p then 71 else 94) else 95) else 93)) else (if 0 ≤ dot (-1,-1,-1) p then (if 0 ≤ dot (0,-1,-1) p then (if 0 ≤ dot (-2,-1,-3) p then 35 else 119) else (if 0 ≤ dot (-2,1,-1) p then 108 else 118)) else (if 0 ≤ dot (-2,-1,-1) p then (if 0 ≤ dot (-2,1,-1) p then 36 else 115) else (if 0 ≤ dot (-2,-3,-1) p then 114 else 92)))) else (if 0 ≤ dot (-1,0,-1) p then (if 0 ≤ dot (-1,-1,-1) p then (if 0 ≤ dot (-1,-4,0) p then (if 0 ≤ dot (-1,-2,-2) p then 101 else (if 0 ≤ dot (-1,2,-2) p then 99 else 73)) else 100) else (if 0 ≤ dot (-1,2,-2) p then (if 0 ≤ dot (-3,-2,-2) p then (if 0 ≤ dot (-3,0,-4) p then 41 else 42) else 45) else 72)) else (if 0 ≤ dot (-1,-1,0) p then (if 0 ≤ dot (-2,0,-1) p then (if 0 ≤ dot (0,-2,1) p then (if 0 ≤ dot (-2,-2,-1) p then 91 else 110) else 111) else 109) else (if 0 ≤ dot (-3,-1,-1) p then 120 else (if 0 ≤ dot (-1,-3,1) p then 37 else (if 0 ≤ dot (-3,-3,1) p then 124 else 125)))))) else (if 0 ≤ dot (0,0,-1) p then (if 0 ≤ dot (-1,-1,0) p then (if 0 ≤ dot (0,-1,0) p then (if 0 ≤ dot (-1,1,1) p then 69 else (if 0 ≤ dot (-1,-3,1) p then (if 0 ≤ dot (-1,3,-1) p then 51 else 50) else 8)) else (if 0 ≤ dot (-1,0,1) p then (if 0 ≤ dot (-1,-2,-1) p then (if 0 ≤ dot (-1,-2,1) p then 26 else 1) else 66) else 2)) else (if 0 ≤ dot (-1,-1,-1) p then (if 0 ≤ dot (0,-1,-1) p then (if 0 ≤ dot (-2,-3,-1) p then 62 else 84) else (if 0 ≤ dot (-2,-1,1) p then 23 else 83)) else (if 0 ≤ dot (-2,-1,-1) p then (if 0 ≤ dot (-2,-1,1) p then 68 else 86) else (if 0 ≤ dot (-2,-1,-3) p then 85 else 25)))) else (if 0 ≤ dot (-1,-1,0) p then (if 0 ≤ dot (-1,-1,-1) p then (if 0 ≤ dot (-1,-2,-2) p then 98 else (if 0 ≤ dot (-1,-2,2) p then (if 0 ≤ dot (-1,0,-4) p then 97 else 96) else 65)) else (if 0 ≤ dot (-1,-2,2) p then (if 0 ≤ dot (-3,-4,0) p then 43 else (if 0 ≤ dot (-3,-2,-2) p then 44 else 6)) else 22)) else (if 0 ≤ dot (-1,0,-1) p then (if 0 ≤ dot (-2,-1,0) p then (if 0 ≤ dot (0,-1,2) p then 74 else (if 0 ≤ dot (-2,-1,-2) p then 67 else 30)) else 31) else (if 0 ≤ dot (-3,-1,-1) p then 123 else (if 0 ≤ dot (-1,1,-3) p then 32 else (if 0 ≤ dot (-3,1,-3) p then 122 else 121))))))) else (if 0 ≤ dot (0,-1,1) p then (if 0 ≤ dot (0,0,-1) p then (if 0 ≤ dot (-1,-1,0) p then (if 0 ≤ dot (-1,0,-1) p then (if 0 ≤ dot (-3,-1,-1) p then (if 0 ≤ dot (-1,1,-3) p then (if 0 ≤ dot (-3,1,-3) p then 39 else 40) else 76) else 4) else (if 0 ≤ dot (-2,-1,0) p then 75 else (if 0 ≤ dot (0,-1,2) p then (if 0 ≤ dot (-2,-1,-2) p then 57 else 16) else 0))) else (if 0 ≤ dot (-1,-1,-1) p then (if 0 ≤ dot (-1,-2,2) p then 14 else (if 0 ≤ dot (-3,-4,0) p then (if 0 ≤ dot (-3,-2,-2) p then 3 else 53) else 52)) else (if 0 ≤ dot (-1,-2,-2) p then (if 0 ≤ dot (-1,-2,2) p then 56 else (if 0 ≤ dot (-1,0,-4) p then 55 else 54)) else 17))) else (if 0 ≤ dot (-1,-1,0) p then (if 0 ≤ dot (-1,-1,-1) p then (if 0 ≤ dot (-2,-1,-1) p then (if 0 ≤ dot (-2,-1,-3) p then 77 else 116) else (if 0 ≤ dot (-2,-1,1) p then 117 else 15)) else (if 0 ≤ dot (0,-1,-1) p then (if 0 ≤ dot (-2,-1,1) p then 112 else 12) else (if 0 ≤ dot (-2,-3,-1) p then 113 else 29))) else (if 0 ≤ dot (0,-1,0) p then (if 0 ≤ dot (-1,0,1) p then 10 else (if 0 ≤ dot (-1,-2,-1) p then 13 else (if 0 ≤ dot (-1,-2,1) p then 11 else 58))) else (if 0 ≤ dot (-1,1,1) p then (if 0 ≤ dot (-1,-3,1) p then 38 else (if 0 ≤ dot (-1,3,-1) p then 127 else 126)) else 59)))) else (if 0 ≤ dot (0,-1,0) p then (if 0 ≤ dot (-1,0,-1) p then (if 0 ≤ dot (-1,-1,0) p then (if 0 ≤ dot (-3,-1,-1) p then (if 0 ≤ dot (-1,-3,1) p then (if 0 ≤ dot (-3,-3,1) p then 48 else 49) else 7) else 5) else (if 0 ≤ dot (-2,0,-1) p then 9 else (if 0 ≤ dot (0,-2,1) p then 60 else (if 0 ≤ dot (-2,-2,-1) p then 19 else 21)))) else (if 0 ≤ dot (-1,-1,-1) p then (if 0 ≤ dot (-1,2,-2) p then 107 else (if 0 ≤ dot (-3,-2,-2) p then 61 else (if 0 ≤ dot (-3,0,-4) p then 106 else 105))) else (if 0 ≤ dot (-1,-4,0) p then 102 else (if 0 ≤ dot (-1,-2,-2) p then (if 0 ≤ dot (-1,2,-2) p then 104 else 103) else 79)))) else (if 0 ≤ dot (-1,0,-1) p then (if 0 ≤ dot (-1,-1,-1) p then (if 0 ≤ dot (-2,1,-1) p then (if 0 ≤ dot (0,-3,-1) p then (if 0 ≤ dot (-2,-3,-1) p then 20 else 90) else 89) else 34) else (if 0 ≤ dot (-2,1,-1) p then (if 0 ≤ dot (-2,-1,-3) p then (if 0 ≤ dot (-4,-1,-3) p then 87 else 88) else 27) else 33)) else (if 0 ≤ dot (0,0,-1) p then (if 0 ≤ dot (-1,1,0) p then 28 else (if 0 ≤ dot (-1,-1,-2) p then 82 else (if 0 ≤ dot (-1,1,-2) p then 81 else 80))) else (if 0 ≤ dot (-1,1,-1) p then (if 0 ≤ dot (-1,1,-3) p then 24 else 63) else (if 0 ≤ dot (-1,1,1) p then 64 else 18)))))))
set_option maxRecDepth 12000 in
theorem locates (p:Vec):hasPoint (locate p) p=true:=by
  rcases p with ⟨x,y,z⟩
  unfold locate
  simp only [dot]
  by_cases h2:0 ≤ (-1:ℤ)*x+(0:ℤ)*y+(0:ℤ)*z
  · simp only [h2,if_true]
    by_cases h4:0 ≤ (0:ℤ)*x+(-1:ℤ)*y+(1:ℤ)*z
    · simp only [h4,if_true]
      by_cases h6:0 ≤ (0:ℤ)*x+(-1:ℤ)*y+(0:ℤ)*z
      · simp only [h6,if_true]
        by_cases h8:0 ≤ (-1:ℤ)*x+(0:ℤ)*y+(-1:ℤ)*z
        · simp only [h8,if_true]
          by_cases h10:0 ≤ (0:ℤ)*x+(0:ℤ)*y+(-1:ℤ)*z
          · simp only [h10,if_true]
            by_cases h12:0 ≤ (-1:ℤ)*x+(1:ℤ)*y+(1:ℤ)*z
            · simp only [h12,if_true]
              simp only [hasPoint,Bool.and_eq_true,decide_eq_true_eq]
              change (0 ≤ (-4:ℤ)*x+(4:ℤ)*y+(4:ℤ)*z ∧ 0 ≤ (0:ℤ)*x+(0:ℤ)*y+(-4:ℤ)*z) ∧ 0 ≤ (0:ℤ)*x+(-4:ℤ)*y+(4:ℤ)*z
              omega
            · simp only [h12,if_false]
              by_cases h14:0 ≤ (-1:ℤ)*x+(-1:ℤ)*y+(3:ℤ)*z
              · simp only [h14,if_true]
                by_cases h16:0 ≤ (-1:ℤ)*x+(1:ℤ)*y+(-3:ℤ)*z
                · simp only [h16,if_true]
                  simp only [hasPoint,Bool.and_eq_true,decide_eq_true_eq]
                  change (0 ≤ (-1:ℤ)*x+(1:ℤ)*y+(-3:ℤ)*z ∧ 0 ≤ (1:ℤ)*x+(-1:ℤ)*y+(-1:ℤ)*z) ∧ 0 ≤ (-2:ℤ)*x+(-2:ℤ)*y+(6:ℤ)*z
                  omega
                · simp only [h16,if_false]
                  simp only [hasPoint,Bool.and_eq_true,decide_eq_true_eq]
                  change (0 ≤ (4:ℤ)*x+(-4:ℤ)*y+(12:ℤ)*z ∧ 0 ≤ (-4:ℤ)*x+(0:ℤ)*y+(0:ℤ)*z) ∧ 0 ≤ (0:ℤ)*x+(0:ℤ)*y+(-4:ℤ)*z
                  omega
              · simp only [h14,if_false]
                simp only [hasPoint,Bool.and_eq_true,decide_eq_true_eq]
                change (0 ≤ (-2:ℤ)*x+(0:ℤ)*y+(0:ℤ)*z ∧ 0 ≤ (2:ℤ)*x+(2:ℤ)*y+(-6:ℤ)*z) ∧ 0 ≤ (0:ℤ)*x+(-2:ℤ)*y+(2:ℤ)*z
                omega
          · simp only [h10,if_false]
            by_cases h12:0 ≤ (-1:ℤ)*x+(1:ℤ)*y+(0:ℤ)*z
            · simp only [h12,if_true]
              by_cases h14:0 ≤ (-1:ℤ)*x+(-1:ℤ)*y+(-2:ℤ)*z
              · simp only [h14,if_true]
                by_cases h16:0 ≤ (-1:ℤ)*x+(1:ℤ)*y+(-2:ℤ)*z
                · simp only [h16,if_true]
                  simp only [hasPoint,Bool.and_eq_true,decide_eq_true_eq]
                  change (0 ≤ (-4:ℤ)*x+(4:ℤ)*y+(-8:ℤ)*z ∧ 0 ≤ (0:ℤ)*x+(-4:ℤ)*y+(0:ℤ)*z) ∧ 0 ≤ (0:ℤ)*x+(0:ℤ)*y+(4:ℤ)*z
                  omega
                · simp only [h16,if_false]
                  simp only [hasPoint,Bool.and_eq_true,decide_eq_true_eq]
                  change (0 ≤ (2:ℤ)*x+(-2:ℤ)*y+(4:ℤ)*z ∧ 0 ≤ (-2:ℤ)*x+(2:ℤ)*y+(0:ℤ)*z) ∧ 0 ≤ (-2:ℤ)*x+(-2:ℤ)*y+(-4:ℤ)*z
                  omega
              · simp only [h14,if_false]
                simp only [hasPoint,Bool.and_eq_true,decide_eq_true_eq]
                change (0 ≤ (0:ℤ)*x+(-4:ℤ)*y+(0:ℤ)*z ∧ 0 ≤ (4:ℤ)*x+(4:ℤ)*y+(8:ℤ)*z) ∧ 0 ≤ (-4:ℤ)*x+(0:ℤ)*y+(-4:ℤ)*z
                omega
            · simp only [h12,if_false]
              simp only [hasPoint,Bool.and_eq_true,decide_eq_true_eq]
              change (0 ≤ (0:ℤ)*x+(0:ℤ)*y+(4:ℤ)*z ∧ 0 ≤ (-4:ℤ)*x+(0:ℤ)*y+(-4:ℤ)*z) ∧ 0 ≤ (4:ℤ)*x+(-4:ℤ)*y+(0:ℤ)*z
              omega
        · simp only [h8,if_false]
          by_cases h10:0 ≤ (-1:ℤ)*x+(-1:ℤ)*y+(-1:ℤ)*z
          · simp only [h10,if_true]
            by_cases h12:0 ≤ (0:ℤ)*x+(-1:ℤ)*y+(-1:ℤ)*z
            · simp only [h12,if_true]
              by_cases h14:0 ≤ (-2:ℤ)*x+(-1:ℤ)*y+(-3:ℤ)*z
              · simp only [h14,if_true]
                simp only [hasPoint,Bool.and_eq_true,decide_eq_true_eq]
                change (0 ≤ (-4:ℤ)*x+(0:ℤ)*y+(0:ℤ)*z ∧ 0 ≤ (-8:ℤ)*x+(-4:ℤ)*y+(-12:ℤ)*z) ∧ 0 ≤ (4:ℤ)*x+(0:ℤ)*y+(4:ℤ)*z
                omega
              · simp only [h14,if_false]
                simp only [hasPoint,Bool.and_eq_true,decide_eq_true_eq]
                change (0 ≤ (4:ℤ)*x+(2:ℤ)*y+(6:ℤ)*z ∧ 0 ≤ (-4:ℤ)*x+(0:ℤ)*y+(0:ℤ)*z) ∧ 0 ≤ (0:ℤ)*x+(-2:ℤ)*y+(-2:ℤ)*z
                omega
            · simp only [h12,if_false]
              by_cases h14:0 ≤ (-2:ℤ)*x+(1:ℤ)*y+(-1:ℤ)*z
              · simp only [h14,if_true]
                simp only [hasPoint,Bool.and_eq_true,decide_eq_true_eq]
                change (0 ≤ (4:ℤ)*x+(0:ℤ)*y+(4:ℤ)*z ∧ 0 ≤ (-8:ℤ)*x+(4:ℤ)*y+(-4:ℤ)*z) ∧ 0 ≤ (-4:ℤ)*x+(-4:ℤ)*y+(-4:ℤ)*z
                omega
              · simp only [h14,if_false]
                simp only [hasPoint,Bool.and_eq_true,decide_eq_true_eq]
                change (0 ≤ (4:ℤ)*x+(-2:ℤ)*y+(2:ℤ)*z ∧ 0 ≤ (0:ℤ)*x+(2:ℤ)*y+(2:ℤ)*z) ∧ 0 ≤ (-4:ℤ)*x+(-4:ℤ)*y+(-4:ℤ)*z
                omega
          · simp only [h10,if_false]
            by_cases h12:0 ≤ (-2:ℤ)*x+(-1:ℤ)*y+(-1:ℤ)*z
            · simp only [h12,if_true]
              by_cases h14:0 ≤ (-2:ℤ)*x+(1:ℤ)*y+(-1:ℤ)*z
              · simp only [h14,if_true]
                simp only [hasPoint,Bool.and_eq_true,decide_eq_true_eq]
                change (0 ≤ (0:ℤ)*x+(-4:ℤ)*y+(0:ℤ)*z ∧ 0 ≤ (4:ℤ)*x+(4:ℤ)*y+(4:ℤ)*z) ∧ 0 ≤ (-8:ℤ)*x+(4:ℤ)*y+(-4:ℤ)*z
                omega
              · simp only [h14,if_false]
                simp only [hasPoint,Bool.and_eq_true,decide_eq_true_eq]
                change (0 ≤ (4:ℤ)*x+(-2:ℤ)*y+(2:ℤ)*z ∧ 0 ≤ (4:ℤ)*x+(4:ℤ)*y+(4:ℤ)*z) ∧ 0 ≤ (-4:ℤ)*x+(-2:ℤ)*y+(-2:ℤ)*z
                omega
            · simp only [h12,if_false]
              by_cases h14:0 ≤ (-2:ℤ)*x+(-3:ℤ)*y+(-1:ℤ)*z
              · simp only [h14,if_true]
                simp only [hasPoint,Bool.and_eq_true,decide_eq_true_eq]
                change (0 ≤ (-4:ℤ)*x+(-6:ℤ)*y+(-2:ℤ)*z ∧ 0 ≤ (4:ℤ)*x+(2:ℤ)*y+(2:ℤ)*z) ∧ 0 ≤ (-4:ℤ)*x+(0:ℤ)*y+(0:ℤ)*z
                omega
              · simp only [h14,if_false]
                simp only [hasPoint,Bool.and_eq_true,decide_eq_true_eq]
                change (0 ≤ (-4:ℤ)*x+(0:ℤ)*y+(0:ℤ)*z ∧ 0 ≤ (0:ℤ)*x+(-4:ℤ)*y+(0:ℤ)*z) ∧ 0 ≤ (8:ℤ)*x+(12:ℤ)*y+(4:ℤ)*z
                omega
      · simp only [h6,if_false]
        by_cases h8:0 ≤ (-1:ℤ)*x+(0:ℤ)*y+(-1:ℤ)*z
        · simp only [h8,if_true]
          by_cases h10:0 ≤ (-1:ℤ)*x+(-1:ℤ)*y+(-1:ℤ)*z
          · simp only [h10,if_true]
            by_cases h12:0 ≤ (-1:ℤ)*x+(-4:ℤ)*y+(0:ℤ)*z
            · simp only [h12,if_true]
              by_cases h14:0 ≤ (-1:ℤ)*x+(-2:ℤ)*y+(-2:ℤ)*z
              · simp only [h14,if_true]
                simp only [hasPoint,Bool.and_eq_true,decide_eq_true_eq]
                change (0 ≤ (0:ℤ)*x+(4:ℤ)*y+(0:ℤ)*z ∧ 0 ≤ (-4:ℤ)*x+(-8:ℤ)*y+(-8:ℤ)*z) ∧ 0 ≤ (0:ℤ)*x+(-4:ℤ)*y+(4:ℤ)*z
                omega
              · simp only [h14,if_false]
                by_cases h16:0 ≤ (-1:ℤ)*x+(2:ℤ)*y+(-2:ℤ)*z
                · simp only [h16,if_true]
                  simp only [hasPoint,Bool.and_eq_true,decide_eq_true_eq]
                  change (0 ≤ (-1:ℤ)*x+(2:ℤ)*y+(-2:ℤ)*z ∧ 0 ≤ (-2:ℤ)*x+(-8:ℤ)*y+(0:ℤ)*z) ∧ 0 ≤ (1:ℤ)*x+(2:ℤ)*y+(2:ℤ)*z
                  omega
                · simp only [h16,if_false]
                  simp only [hasPoint,Bool.and_eq_true,decide_eq_true_eq]
                  change (0 ≤ (4:ℤ)*x+(-8:ℤ)*y+(8:ℤ)*z ∧ 0 ≤ (0:ℤ)*x+(4:ℤ)*y+(0:ℤ)*z) ∧ 0 ≤ (-4:ℤ)*x+(-4:ℤ)*y+(-4:ℤ)*z
                  omega
            · simp only [h12,if_false]
              simp only [hasPoint,Bool.and_eq_true,decide_eq_true_eq]
              change (0 ≤ (-2:ℤ)*x+(-2:ℤ)*y+(-2:ℤ)*z ∧ 0 ≤ (0:ℤ)*x+(-2:ℤ)*y+(2:ℤ)*z) ∧ 0 ≤ (2:ℤ)*x+(8:ℤ)*y+(0:ℤ)*z
              omega
          · simp only [h10,if_false]
            by_cases h12:0 ≤ (-1:ℤ)*x+(2:ℤ)*y+(-2:ℤ)*z
            · simp only [h12,if_true]
              by_cases h14:0 ≤ (-3:ℤ)*x+(-2:ℤ)*y+(-2:ℤ)*z
              · simp only [h14,if_true]
                by_cases h16:0 ≤ (-3:ℤ)*x+(0:ℤ)*y+(-4:ℤ)*z
                · simp only [h16,if_true]
                  simp only [hasPoint,Bool.and_eq_true,decide_eq_true_eq]
                  change (0 ≤ (2:ℤ)*x+(2:ℤ)*y+(2:ℤ)*z ∧ 0 ≤ (-6:ℤ)*x+(0:ℤ)*y+(-8:ℤ)*z) ∧ 0 ≤ (0:ℤ)*x+(-2:ℤ)*y+(2:ℤ)*z
                  omega
                · simp only [h16,if_false]
                  simp only [hasPoint,Bool.and_eq_true,decide_eq_true_eq]
                  change (0 ≤ (-1:ℤ)*x+(2:ℤ)*y+(-2:ℤ)*z ∧ 0 ≤ (-3:ℤ)*x+(-2:ℤ)*y+(-2:ℤ)*z) ∧ 0 ≤ (6:ℤ)*x+(0:ℤ)*y+(8:ℤ)*z
                  omega
              · simp only [h14,if_false]
                simp only [hasPoint,Bool.and_eq_true,decide_eq_true_eq]
                change (0 ≤ (-4:ℤ)*x+(0:ℤ)*y+(-4:ℤ)*z ∧ 0 ≤ (0:ℤ)*x+(-4:ℤ)*y+(4:ℤ)*z) ∧ 0 ≤ (12:ℤ)*x+(8:ℤ)*y+(8:ℤ)*z
                omega
            · simp only [h12,if_false]
              simp only [hasPoint,Bool.and_eq_true,decide_eq_true_eq]
              change (0 ≤ (4:ℤ)*x+(-8:ℤ)*y+(8:ℤ)*z ∧ 0 ≤ (4:ℤ)*x+(4:ℤ)*y+(4:ℤ)*z) ∧ 0 ≤ (-4:ℤ)*x+(0:ℤ)*y+(-4:ℤ)*z
              omega
        · simp only [h8,if_false]
          by_cases h10:0 ≤ (-1:ℤ)*x+(-1:ℤ)*y+(0:ℤ)*z
          · simp only [h10,if_true]
            by_cases h12:0 ≤ (-2:ℤ)*x+(0:ℤ)*y+(-1:ℤ)*z
            · simp only [h12,if_true]
              by_cases h14:0 ≤ (0:ℤ)*x+(-2:ℤ)*y+(1:ℤ)*z
              · simp only [h14,if_true]
                by_cases h16:0 ≤ (-2:ℤ)*x+(-2:ℤ)*y+(-1:ℤ)*z
                · simp only [h16,if_true]
                  simp only [hasPoint,Bool.and_eq_true,decide_eq_true_eq]
                  change (0 ≤ (4:ℤ)*x+(0:ℤ)*y+(4:ℤ)*z ∧ 0 ≤ (0:ℤ)*x+(4:ℤ)*y+(0:ℤ)*z) ∧ 0 ≤ (-8:ℤ)*x+(-8:ℤ)*y+(-4:ℤ)*z
                  omega
                · simp only [h16,if_false]
                  simp only [hasPoint,Bool.and_eq_true,decide_eq_true_eq]
                  change (0 ≤ (4:ℤ)*x+(4:ℤ)*y+(2:ℤ)*z ∧ 0 ≤ (-4:ℤ)*x+(0:ℤ)*y+(-2:ℤ)*z) ∧ 0 ≤ (0:ℤ)*x+(-4:ℤ)*y+(2:ℤ)*z
                  omega
              · simp only [h14,if_false]
                simp only [hasPoint,Bool.and_eq_true,decide_eq_true_eq]
                change (0 ≤ (4:ℤ)*x+(0:ℤ)*y+(4:ℤ)*z ∧ 0 ≤ (0:ℤ)*x+(8:ℤ)*y+(-4:ℤ)*z) ∧ 0 ≤ (-4:ℤ)*x+(-4:ℤ)*y+(0:ℤ)*z
                omega
            · simp only [h12,if_false]
              simp only [hasPoint,Bool.and_eq_true,decide_eq_true_eq]
              change (0 ≤ (0:ℤ)*x+(4:ℤ)*y+(0:ℤ)*z ∧ 0 ≤ (-4:ℤ)*x+(-4:ℤ)*y+(0:ℤ)*z) ∧ 0 ≤ (8:ℤ)*x+(0:ℤ)*y+(4:ℤ)*z
              omega
          · simp only [h10,if_false]
            by_cases h12:0 ≤ (-3:ℤ)*x+(-1:ℤ)*y+(-1:ℤ)*z
            · simp only [h12,if_true]
              simp only [hasPoint,Bool.and_eq_true,decide_eq_true_eq]
              change (0 ≤ (4:ℤ)*x+(4:ℤ)*y+(0:ℤ)*z ∧ 0 ≤ (-12:ℤ)*x+(-4:ℤ)*y+(-4:ℤ)*z) ∧ 0 ≤ (0:ℤ)*x+(-4:ℤ)*y+(4:ℤ)*z
              omega
            · simp only [h12,if_false]
              by_cases h14:0 ≤ (-1:ℤ)*x+(-3:ℤ)*y+(1:ℤ)*z
              · simp only [h14,if_true]
                simp only [hasPoint,Bool.and_eq_true,decide_eq_true_eq]
                change (0 ≤ (4:ℤ)*x+(4:ℤ)*y+(0:ℤ)*z ∧ 0 ≤ (-4:ℤ)*x+(0:ℤ)*y+(0:ℤ)*z) ∧ 0 ≤ (-4:ℤ)*x+(-12:ℤ)*y+(4:ℤ)*z
                omega
              · simp only [h14,if_false]
                by_cases h16:0 ≤ (-3:ℤ)*x+(-3:ℤ)*y+(1:ℤ)*z
                · simp only [h16,if_true]
                  simp only [hasPoint,Bool.and_eq_true,decide_eq_true_eq]
                  change (0 ≤ (3:ℤ)*x+(1:ℤ)*y+(1:ℤ)*z ∧ 0 ≤ (1:ℤ)*x+(3:ℤ)*y+(-1:ℤ)*z) ∧ 0 ≤ (-6:ℤ)*x+(-6:ℤ)*y+(2:ℤ)*z
                  omega
                · simp only [h16,if_false]
                  simp only [hasPoint,Bool.and_eq_true,decide_eq_true_eq]
                  change (0 ≤ (0:ℤ)*x+(-2:ℤ)*y+(2:ℤ)*z ∧ 0 ≤ (6:ℤ)*x+(6:ℤ)*y+(-2:ℤ)*z) ∧ 0 ≤ (-2:ℤ)*x+(0:ℤ)*y+(0:ℤ)*z
                  omega
    · simp only [h4,if_false]
      by_cases h6:0 ≤ (0:ℤ)*x+(0:ℤ)*y+(-1:ℤ)*z
      · simp only [h6,if_true]
        by_cases h8:0 ≤ (-1:ℤ)*x+(-1:ℤ)*y+(0:ℤ)*z
        · simp only [h8,if_true]
          by_cases h10:0 ≤ (0:ℤ)*x+(-1:ℤ)*y+(0:ℤ)*z
          · simp only [h10,if_true]
            by_cases h12:0 ≤ (-1:ℤ)*x+(1:ℤ)*y+(1:ℤ)*z
            · simp only [h12,if_true]
              simp only [hasPoint,Bool.and_eq_true,decide_eq_true_eq]
              change (0 ≤ (-4:ℤ)*x+(4:ℤ)*y+(4:ℤ)*z ∧ 0 ≤ (0:ℤ)*x+(4:ℤ)*y+(-4:ℤ)*z) ∧ 0 ≤ (0:ℤ)*x+(-4:ℤ)*y+(0:ℤ)*z
              omega
            · simp only [h12,if_false]
              by_cases h14:0 ≤ (-1:ℤ)*x+(-3:ℤ)*y+(1:ℤ)*z
              · simp only [h14,if_true]
                by_cases h16:0 ≤ (-1:ℤ)*x+(3:ℤ)*y+(-1:ℤ)*z
                · simp only [h16,if_true]
                  simp only [hasPoint,Bool.and_eq_true,decide_eq_true_eq]
                  change (0 ≤ (1:ℤ)*x+(-1:ℤ)*y+(-1:ℤ)*z ∧ 0 ≤ (-1:ℤ)*x+(-3:ℤ)*y+(1:ℤ)*z) ∧ 0 ≤ (-2:ℤ)*x+(6:ℤ)*y+(-2:ℤ)*z
                  omega
                · simp only [h16,if_false]
                  simp only [hasPoint,Bool.and_eq_true,decide_eq_true_eq]
                  change (0 ≤ (0:ℤ)*x+(2:ℤ)*y+(-2:ℤ)*z ∧ 0 ≤ (2:ℤ)*x+(-6:ℤ)*y+(2:ℤ)*z) ∧ 0 ≤ (-2:ℤ)*x+(0:ℤ)*y+(0:ℤ)*z
                  omega
              · simp only [h14,if_false]
                simp only [hasPoint,Bool.and_eq_true,decide_eq_true_eq]
                change (0 ≤ (0:ℤ)*x+(-4:ℤ)*y+(0:ℤ)*z ∧ 0 ≤ (-4:ℤ)*x+(0:ℤ)*y+(0:ℤ)*z) ∧ 0 ≤ (4:ℤ)*x+(12:ℤ)*y+(-4:ℤ)*z
                omega
          · simp only [h10,if_false]
            by_cases h12:0 ≤ (-1:ℤ)*x+(0:ℤ)*y+(1:ℤ)*z
            · simp only [h12,if_true]
              by_cases h14:0 ≤ (-1:ℤ)*x+(-2:ℤ)*y+(-1:ℤ)*z
              · simp only [h14,if_true]
                by_cases h16:0 ≤ (-1:ℤ)*x+(-2:ℤ)*y+(1:ℤ)*z
                · simp only [h16,if_true]
                  simp only [hasPoint,Bool.and_eq_true,decide_eq_true_eq]
                  change (0 ≤ (-4:ℤ)*x+(-8:ℤ)*y+(4:ℤ)*z ∧ 0 ≤ (0:ℤ)*x+(4:ℤ)*y+(0:ℤ)*z) ∧ 0 ≤ (0:ℤ)*x+(0:ℤ)*y+(-4:ℤ)*z
                  omega
                · simp only [h16,if_false]
                  simp only [hasPoint,Bool.and_eq_true,decide_eq_true_eq]
                  change (0 ≤ (-2:ℤ)*x+(-4:ℤ)*y+(-2:ℤ)*z ∧ 0 ≤ (-2:ℤ)*x+(0:ℤ)*y+(2:ℤ)*z) ∧ 0 ≤ (2:ℤ)*x+(4:ℤ)*y+(-2:ℤ)*z
                  omega
              · simp only [h14,if_false]
                simp only [hasPoint,Bool.and_eq_true,decide_eq_true_eq]
                change (0 ≤ (4:ℤ)*x+(8:ℤ)*y+(4:ℤ)*z ∧ 0 ≤ (0:ℤ)*x+(0:ℤ)*y+(-4:ℤ)*z) ∧ 0 ≤ (-4:ℤ)*x+(-4:ℤ)*y+(0:ℤ)*z
                omega
            · simp only [h12,if_false]
              simp only [hasPoint,Bool.and_eq_true,decide_eq_true_eq]
              change (0 ≤ (-4:ℤ)*x+(-4:ℤ)*y+(0:ℤ)*z ∧ 0 ≤ (0:ℤ)*x+(4:ℤ)*y+(0:ℤ)*z) ∧ 0 ≤ (4:ℤ)*x+(0:ℤ)*y+(-4:ℤ)*z
              omega
        · simp only [h8,if_false]
          by_cases h10:0 ≤ (-1:ℤ)*x+(-1:ℤ)*y+(-1:ℤ)*z
          · simp only [h10,if_true]
            by_cases h12:0 ≤ (0:ℤ)*x+(-1:ℤ)*y+(-1:ℤ)*z
            · simp only [h12,if_true]
              by_cases h14:0 ≤ (-2:ℤ)*x+(-3:ℤ)*y+(-1:ℤ)*z
              · simp only [h14,if_true]
                simp only [hasPoint,Bool.and_eq_true,decide_eq_true_eq]
                change (0 ≤ (4:ℤ)*x+(4:ℤ)*y+(0:ℤ)*z ∧ 0 ≤ (-8:ℤ)*x+(-12:ℤ)*y+(-4:ℤ)*z) ∧ 0 ≤ (-4:ℤ)*x+(0:ℤ)*y+(0:ℤ)*z
                omega
              · simp only [h14,if_false]
                simp only [hasPoint,Bool.and_eq_true,decide_eq_true_eq]
                change (0 ≤ (4:ℤ)*x+(6:ℤ)*y+(2:ℤ)*z ∧ 0 ≤ (0:ℤ)*x+(-2:ℤ)*y+(-2:ℤ)*z) ∧ 0 ≤ (-4:ℤ)*x+(0:ℤ)*y+(0:ℤ)*z
                omega
            · simp only [h12,if_false]
              by_cases h14:0 ≤ (-2:ℤ)*x+(-1:ℤ)*y+(1:ℤ)*z
              · simp only [h14,if_true]
                simp only [hasPoint,Bool.and_eq_true,decide_eq_true_eq]
                change (0 ≤ (4:ℤ)*x+(4:ℤ)*y+(0:ℤ)*z ∧ 0 ≤ (-4:ℤ)*x+(-4:ℤ)*y+(-4:ℤ)*z) ∧ 0 ≤ (-8:ℤ)*x+(-4:ℤ)*y+(4:ℤ)*z
                omega
              · simp only [h14,if_false]
                simp only [hasPoint,Bool.and_eq_true,decide_eq_true_eq]
                change (0 ≤ (4:ℤ)*x+(2:ℤ)*y+(-2:ℤ)*z ∧ 0 ≤ (-4:ℤ)*x+(-4:ℤ)*y+(-4:ℤ)*z) ∧ 0 ≤ (0:ℤ)*x+(2:ℤ)*y+(2:ℤ)*z
                omega
          · simp only [h10,if_false]
            by_cases h12:0 ≤ (-2:ℤ)*x+(-1:ℤ)*y+(-1:ℤ)*z
            · simp only [h12,if_true]
              by_cases h14:0 ≤ (-2:ℤ)*x+(-1:ℤ)*y+(1:ℤ)*z
              · simp only [h14,if_true]
                simp only [hasPoint,Bool.and_eq_true,decide_eq_true_eq]
                change (0 ≤ (4:ℤ)*x+(4:ℤ)*y+(4:ℤ)*z ∧ 0 ≤ (0:ℤ)*x+(0:ℤ)*y+(-4:ℤ)*z) ∧ 0 ≤ (-8:ℤ)*x+(-4:ℤ)*y+(4:ℤ)*z
                omega
              · simp only [h14,if_false]
                simp only [hasPoint,Bool.and_eq_true,decide_eq_true_eq]
                change (0 ≤ (4:ℤ)*x+(2:ℤ)*y+(-2:ℤ)*z ∧ 0 ≤ (-4:ℤ)*x+(-2:ℤ)*y+(-2:ℤ)*z) ∧ 0 ≤ (4:ℤ)*x+(4:ℤ)*y+(4:ℤ)*z
                omega
            · simp only [h12,if_false]
              by_cases h14:0 ≤ (-2:ℤ)*x+(-1:ℤ)*y+(-3:ℤ)*z
              · simp only [h14,if_true]
                simp only [hasPoint,Bool.and_eq_true,decide_eq_true_eq]
                change (0 ≤ (-4:ℤ)*x+(-2:ℤ)*y+(-6:ℤ)*z ∧ 0 ≤ (-4:ℤ)*x+(0:ℤ)*y+(0:ℤ)*z) ∧ 0 ≤ (4:ℤ)*x+(2:ℤ)*y+(2:ℤ)*z
                omega
              · simp only [h14,if_false]
                simp only [hasPoint,Bool.and_eq_true,decide_eq_true_eq]
                change (0 ≤ (8:ℤ)*x+(4:ℤ)*y+(12:ℤ)*z ∧ 0 ≤ (0:ℤ)*x+(0:ℤ)*y+(-4:ℤ)*z) ∧ 0 ≤ (-4:ℤ)*x+(0:ℤ)*y+(0:ℤ)*z
                omega
      · simp only [h6,if_false]
        by_cases h8:0 ≤ (-1:ℤ)*x+(-1:ℤ)*y+(0:ℤ)*z
        · simp only [h8,if_true]
          by_cases h10:0 ≤ (-1:ℤ)*x+(-1:ℤ)*y+(-1:ℤ)*z
          · simp only [h10,if_true]
            by_cases h12:0 ≤ (-1:ℤ)*x+(-2:ℤ)*y+(-2:ℤ)*z
            · simp only [h12,if_true]
              simp only [hasPoint,Bool.and_eq_true,decide_eq_true_eq]
              change (0 ≤ (0:ℤ)*x+(0:ℤ)*y+(4:ℤ)*z ∧ 0 ≤ (0:ℤ)*x+(4:ℤ)*y+(-4:ℤ)*z) ∧ 0 ≤ (-4:ℤ)*x+(-8:ℤ)*y+(-8:ℤ)*z
              omega
            · simp only [h12,if_false]
              by_cases h14:0 ≤ (-1:ℤ)*x+(-2:ℤ)*y+(2:ℤ)*z
              · simp only [h14,if_true]
                by_cases h16:0 ≤ (-1:ℤ)*x+(0:ℤ)*y+(-4:ℤ)*z
                · simp only [h16,if_true]
                  simp only [hasPoint,Bool.and_eq_true,decide_eq_true_eq]
                  change (0 ≤ (-1:ℤ)*x+(-2:ℤ)*y+(2:ℤ)*z ∧ 0 ≤ (1:ℤ)*x+(2:ℤ)*y+(2:ℤ)*z) ∧ 0 ≤ (-2:ℤ)*x+(0:ℤ)*y+(-8:ℤ)*z
                  omega
                · simp only [h16,if_false]
                  simp only [hasPoint,Bool.and_eq_true,decide_eq_true_eq]
                  change (0 ≤ (-2:ℤ)*x+(-2:ℤ)*y+(-2:ℤ)*z ∧ 0 ≤ (2:ℤ)*x+(0:ℤ)*y+(8:ℤ)*z) ∧ 0 ≤ (0:ℤ)*x+(2:ℤ)*y+(-2:ℤ)*z
                  omega
              · simp only [h14,if_false]
                simp only [hasPoint,Bool.and_eq_true,decide_eq_true_eq]
                change (0 ≤ (4:ℤ)*x+(8:ℤ)*y+(-8:ℤ)*z ∧ 0 ≤ (-4:ℤ)*x+(-4:ℤ)*y+(-4:ℤ)*z) ∧ 0 ≤ (0:ℤ)*x+(0:ℤ)*y+(4:ℤ)*z
                omega
          · simp only [h10,if_false]
            by_cases h12:0 ≤ (-1:ℤ)*x+(-2:ℤ)*y+(2:ℤ)*z
            · simp only [h12,if_true]
              by_cases h14:0 ≤ (-3:ℤ)*x+(-4:ℤ)*y+(0:ℤ)*z
              · simp only [h14,if_true]
                simp only [hasPoint,Bool.and_eq_true,decide_eq_true_eq]
                change (0 ≤ (2:ℤ)*x+(2:ℤ)*y+(2:ℤ)*z ∧ 0 ≤ (0:ℤ)*x+(2:ℤ)*y+(-2:ℤ)*z) ∧ 0 ≤ (-6:ℤ)*x+(-8:ℤ)*y+(0:ℤ)*z
                omega
              · simp only [h14,if_false]
                by_cases h16:0 ≤ (-3:ℤ)*x+(-2:ℤ)*y+(-2:ℤ)*z
                · simp only [h16,if_true]
                  simp only [hasPoint,Bool.and_eq_true,decide_eq_true_eq]
                  change (0 ≤ (-1:ℤ)*x+(-2:ℤ)*y+(2:ℤ)*z ∧ 0 ≤ (6:ℤ)*x+(8:ℤ)*y+(0:ℤ)*z) ∧ 0 ≤ (-3:ℤ)*x+(-2:ℤ)*y+(-2:ℤ)*z
                  omega
                · simp only [h16,if_false]
                  simp only [hasPoint,Bool.and_eq_true,decide_eq_true_eq]
                  change (0 ≤ (-4:ℤ)*x+(-4:ℤ)*y+(0:ℤ)*z ∧ 0 ≤ (12:ℤ)*x+(8:ℤ)*y+(8:ℤ)*z) ∧ 0 ≤ (0:ℤ)*x+(4:ℤ)*y+(-4:ℤ)*z
                  omega
            · simp only [h12,if_false]
              simp only [hasPoint,Bool.and_eq_true,decide_eq_true_eq]
              change (0 ≤ (4:ℤ)*x+(8:ℤ)*y+(-8:ℤ)*z ∧ 0 ≤ (-4:ℤ)*x+(-4:ℤ)*y+(0:ℤ)*z) ∧ 0 ≤ (4:ℤ)*x+(4:ℤ)*y+(4:ℤ)*z
              omega
        · simp only [h8,if_false]
          by_cases h10:0 ≤ (-1:ℤ)*x+(0:ℤ)*y+(-1:ℤ)*z
          · simp only [h10,if_true]
            by_cases h12:0 ≤ (-2:ℤ)*x+(-1:ℤ)*y+(0:ℤ)*z
            · simp only [h12,if_true]
              by_cases h14:0 ≤ (0:ℤ)*x+(-1:ℤ)*y+(2:ℤ)*z
              · simp only [h14,if_true]
                simp only [hasPoint,Bool.and_eq_true,decide_eq_true_eq]
                change (0 ≤ (4:ℤ)*x+(4:ℤ)*y+(0:ℤ)*z ∧ 0 ≤ (-4:ℤ)*x+(0:ℤ)*y+(-4:ℤ)*z) ∧ 0 ≤ (0:ℤ)*x+(-4:ℤ)*y+(8:ℤ)*z
                omega
              · simp only [h14,if_false]
                by_cases h16:0 ≤ (-2:ℤ)*x+(-1:ℤ)*y+(-2:ℤ)*z
                · simp only [h16,if_true]
                  simp only [hasPoint,Bool.and_eq_true,decide_eq_true_eq]
                  change (0 ≤ (4:ℤ)*x+(4:ℤ)*y+(0:ℤ)*z ∧ 0 ≤ (-8:ℤ)*x+(-4:ℤ)*y+(-8:ℤ)*z) ∧ 0 ≤ (0:ℤ)*x+(0:ℤ)*y+(4:ℤ)*z
                  omega
                · simp only [h16,if_false]
                  simp only [hasPoint,Bool.and_eq_true,decide_eq_true_eq]
                  change (0 ≤ (4:ℤ)*x+(2:ℤ)*y+(4:ℤ)*z ∧ 0 ≤ (0:ℤ)*x+(2:ℤ)*y+(-4:ℤ)*z) ∧ 0 ≤ (-4:ℤ)*x+(-2:ℤ)*y+(0:ℤ)*z
                  omega
            · simp only [h12,if_false]
              simp only [hasPoint,Bool.and_eq_true,decide_eq_true_eq]
              change (0 ≤ (0:ℤ)*x+(0:ℤ)*y+(4:ℤ)*z ∧ 0 ≤ (8:ℤ)*x+(4:ℤ)*y+(0:ℤ)*z) ∧ 0 ≤ (-4:ℤ)*x+(0:ℤ)*y+(-4:ℤ)*z
              omega
          · simp only [h10,if_false]
            by_cases h12:0 ≤ (-3:ℤ)*x+(-1:ℤ)*y+(-1:ℤ)*z
            · simp only [h12,if_true]
              simp only [hasPoint,Bool.and_eq_true,decide_eq_true_eq]
              change (0 ≤ (4:ℤ)*x+(0:ℤ)*y+(4:ℤ)*z ∧ 0 ≤ (0:ℤ)*x+(4:ℤ)*y+(-4:ℤ)*z) ∧ 0 ≤ (-12:ℤ)*x+(-4:ℤ)*y+(-4:ℤ)*z
              omega
            · simp only [h12,if_false]
              by_cases h14:0 ≤ (-1:ℤ)*x+(1:ℤ)*y+(-3:ℤ)*z
              · simp only [h14,if_true]
                simp only [hasPoint,Bool.and_eq_true,decide_eq_true_eq]
                change (0 ≤ (-4:ℤ)*x+(0:ℤ)*y+(0:ℤ)*z ∧ 0 ≤ (4:ℤ)*x+(0:ℤ)*y+(4:ℤ)*z) ∧ 0 ≤ (-4:ℤ)*x+(4:ℤ)*y+(-12:ℤ)*z
                omega
              · simp only [h14,if_false]
                by_cases h16:0 ≤ (-3:ℤ)*x+(1:ℤ)*y+(-3:ℤ)*z
                · simp only [h16,if_true]
                  simp only [hasPoint,Bool.and_eq_true,decide_eq_true_eq]
                  change (0 ≤ (1:ℤ)*x+(-1:ℤ)*y+(3:ℤ)*z ∧ 0 ≤ (3:ℤ)*x+(1:ℤ)*y+(1:ℤ)*z) ∧ 0 ≤ (-6:ℤ)*x+(2:ℤ)*y+(-6:ℤ)*z
                  omega
                · simp only [h16,if_false]
                  simp only [hasPoint,Bool.and_eq_true,decide_eq_true_eq]
                  change (0 ≤ (-2:ℤ)*x+(0:ℤ)*y+(0:ℤ)*z ∧ 0 ≤ (6:ℤ)*x+(-2:ℤ)*y+(6:ℤ)*z) ∧ 0 ≤ (0:ℤ)*x+(2:ℤ)*y+(-2:ℤ)*z
                  omega
  · simp only [h2,if_false]
    by_cases h4:0 ≤ (0:ℤ)*x+(-1:ℤ)*y+(1:ℤ)*z
    · simp only [h4,if_true]
      by_cases h6:0 ≤ (0:ℤ)*x+(0:ℤ)*y+(-1:ℤ)*z
      · simp only [h6,if_true]
        by_cases h8:0 ≤ (-1:ℤ)*x+(-1:ℤ)*y+(0:ℤ)*z
        · simp only [h8,if_true]
          by_cases h10:0 ≤ (-1:ℤ)*x+(0:ℤ)*y+(-1:ℤ)*z
          · simp only [h10,if_true]
            by_cases h12:0 ≤ (-3:ℤ)*x+(-1:ℤ)*y+(-1:ℤ)*z
            · simp only [h12,if_true]
              by_cases h14:0 ≤ (-1:ℤ)*x+(1:ℤ)*y+(-3:ℤ)*z
              · simp only [h14,if_true]
                by_cases h16:0 ≤ (-3:ℤ)*x+(1:ℤ)*y+(-3:ℤ)*z
                · simp only [h16,if_true]
                  simp only [hasPoint,Bool.and_eq_true,decide_eq_true_eq]
                  change (0 ≤ (2:ℤ)*x+(0:ℤ)*y+(0:ℤ)*z ∧ 0 ≤ (0:ℤ)*x+(-2:ℤ)*y+(2:ℤ)*z) ∧ 0 ≤ (-6:ℤ)*x+(2:ℤ)*y+(-6:ℤ)*z
                  omega
                · simp only [h16,if_false]
                  simp only [hasPoint,Bool.and_eq_true,decide_eq_true_eq]
                  change (0 ≤ (-1:ℤ)*x+(1:ℤ)*y+(-3:ℤ)*z ∧ 0 ≤ (6:ℤ)*x+(-2:ℤ)*y+(6:ℤ)*z) ∧ 0 ≤ (-3:ℤ)*x+(-1:ℤ)*y+(-1:ℤ)*z
                  omega
              · simp only [h14,if_false]
                simp only [hasPoint,Bool.and_eq_true,decide_eq_true_eq]
                change (0 ≤ (4:ℤ)*x+(-4:ℤ)*y+(12:ℤ)*z ∧ 0 ≤ (-4:ℤ)*x+(0:ℤ)*y+(-4:ℤ)*z) ∧ 0 ≤ (4:ℤ)*x+(0:ℤ)*y+(0:ℤ)*z
                omega
            · simp only [h12,if_false]
              simp only [hasPoint,Bool.and_eq_true,decide_eq_true_eq]
              change (0 ≤ (-4:ℤ)*x+(0:ℤ)*y+(-4:ℤ)*z ∧ 0 ≤ (12:ℤ)*x+(4:ℤ)*y+(4:ℤ)*z) ∧ 0 ≤ (0:ℤ)*x+(-4:ℤ)*y+(4:ℤ)*z
              omega
          · simp only [h10,if_false]
            by_cases h12:0 ≤ (-2:ℤ)*x+(-1:ℤ)*y+(0:ℤ)*z
            · simp only [h12,if_true]
              simp only [hasPoint,Bool.and_eq_true,decide_eq_true_eq]
              change (0 ≤ (-8:ℤ)*x+(-4:ℤ)*y+(0:ℤ)*z ∧ 0 ≤ (0:ℤ)*x+(0:ℤ)*y+(-4:ℤ)*z) ∧ 0 ≤ (4:ℤ)*x+(0:ℤ)*y+(4:ℤ)*z
              omega
            · simp only [h12,if_false]
              by_cases h14:0 ≤ (0:ℤ)*x+(-1:ℤ)*y+(2:ℤ)*z
              · simp only [h14,if_true]
                by_cases h16:0 ≤ (-2:ℤ)*x+(-1:ℤ)*y+(-2:ℤ)*z
                · simp only [h16,if_true]
                  simp only [hasPoint,Bool.and_eq_true,decide_eq_true_eq]
                  change (0 ≤ (0:ℤ)*x+(-2:ℤ)*y+(4:ℤ)*z ∧ 0 ≤ (-4:ℤ)*x+(-2:ℤ)*y+(-4:ℤ)*z) ∧ 0 ≤ (4:ℤ)*x+(2:ℤ)*y+(0:ℤ)*z
                  omega
                · simp only [h16,if_false]
                  simp only [hasPoint,Bool.and_eq_true,decide_eq_true_eq]
                  change (0 ≤ (-4:ℤ)*x+(-4:ℤ)*y+(0:ℤ)*z ∧ 0 ≤ (0:ℤ)*x+(0:ℤ)*y+(-4:ℤ)*z) ∧ 0 ≤ (8:ℤ)*x+(4:ℤ)*y+(8:ℤ)*z
                  omega
              · simp only [h14,if_false]
                simp only [hasPoint,Bool.and_eq_true,decide_eq_true_eq]
                change (0 ≤ (0:ℤ)*x+(4:ℤ)*y+(-8:ℤ)*z ∧ 0 ≤ (4:ℤ)*x+(0:ℤ)*y+(4:ℤ)*z) ∧ 0 ≤ (-4:ℤ)*x+(-4:ℤ)*y+(0:ℤ)*z
                omega
        · simp only [h8,if_false]
          by_cases h10:0 ≤ (-1:ℤ)*x+(-1:ℤ)*y+(-1:ℤ)*z
          · simp only [h10,if_true]
            by_cases h12:0 ≤ (-1:ℤ)*x+(-2:ℤ)*y+(2:ℤ)*z
            · simp only [h12,if_true]
              simp only [hasPoint,Bool.and_eq_true,decide_eq_true_eq]
              change (0 ≤ (4:ℤ)*x+(4:ℤ)*y+(0:ℤ)*z ∧ 0 ≤ (-4:ℤ)*x+(-8:ℤ)*y+(8:ℤ)*z) ∧ 0 ≤ (-4:ℤ)*x+(-4:ℤ)*y+(-4:ℤ)*z
              omega
            · simp only [h12,if_false]
              by_cases h14:0 ≤ (-3:ℤ)*x+(-4:ℤ)*y+(0:ℤ)*z
              · simp only [h14,if_true]
                by_cases h16:0 ≤ (-3:ℤ)*x+(-2:ℤ)*y+(-2:ℤ)*z
                · simp only [h16,if_true]
                  simp only [hasPoint,Bool.and_eq_true,decide_eq_true_eq]
                  change (0 ≤ (4:ℤ)*x+(4:ℤ)*y+(0:ℤ)*z ∧ 0 ≤ (0:ℤ)*x+(-4:ℤ)*y+(4:ℤ)*z) ∧ 0 ≤ (-12:ℤ)*x+(-8:ℤ)*y+(-8:ℤ)*z
                  omega
                · simp only [h16,if_false]
                  simp only [hasPoint,Bool.and_eq_true,decide_eq_true_eq]
                  change (0 ≤ (3:ℤ)*x+(2:ℤ)*y+(2:ℤ)*z ∧ 0 ≤ (-6:ℤ)*x+(-8:ℤ)*y+(0:ℤ)*z) ∧ 0 ≤ (1:ℤ)*x+(2:ℤ)*y+(-2:ℤ)*z
                  omega
              · simp only [h14,if_false]
                simp only [hasPoint,Bool.and_eq_true,decide_eq_true_eq]
                change (0 ≤ (0:ℤ)*x+(-2:ℤ)*y+(2:ℤ)*z ∧ 0 ≤ (-2:ℤ)*x+(-2:ℤ)*y+(-2:ℤ)*z) ∧ 0 ≤ (6:ℤ)*x+(8:ℤ)*y+(0:ℤ)*z
                omega
          · simp only [h10,if_false]
            by_cases h12:0 ≤ (-1:ℤ)*x+(-2:ℤ)*y+(-2:ℤ)*z
            · simp only [h12,if_true]
              by_cases h14:0 ≤ (-1:ℤ)*x+(-2:ℤ)*y+(2:ℤ)*z
              · simp only [h14,if_true]
                simp only [hasPoint,Bool.and_eq_true,decide_eq_true_eq]
                change (0 ≤ (0:ℤ)*x+(0:ℤ)*y+(-4:ℤ)*z ∧ 0 ≤ (4:ℤ)*x+(4:ℤ)*y+(4:ℤ)*z) ∧ 0 ≤ (-4:ℤ)*x+(-8:ℤ)*y+(8:ℤ)*z
                omega
              · simp only [h14,if_false]
                by_cases h16:0 ≤ (-1:ℤ)*x+(0:ℤ)*y+(-4:ℤ)*z
                · simp only [h16,if_true]
                  simp only [hasPoint,Bool.and_eq_true,decide_eq_true_eq]
                  change (0 ≤ (0:ℤ)*x+(-2:ℤ)*y+(2:ℤ)*z ∧ 0 ≤ (-2:ℤ)*x+(0:ℤ)*y+(-8:ℤ)*z) ∧ 0 ≤ (2:ℤ)*x+(2:ℤ)*y+(2:ℤ)*z
                  omega
                · simp only [h16,if_false]
                  simp only [hasPoint,Bool.and_eq_true,decide_eq_true_eq]
                  change (0 ≤ (-1:ℤ)*x+(-2:ℤ)*y+(-2:ℤ)*z ∧ 0 ≤ (1:ℤ)*x+(2:ℤ)*y+(-2:ℤ)*z) ∧ 0 ≤ (2:ℤ)*x+(0:ℤ)*y+(8:ℤ)*z
                  omega
            · simp only [h12,if_false]
              simp only [hasPoint,Bool.and_eq_true,decide_eq_true_eq]
              change (0 ≤ (4:ℤ)*x+(8:ℤ)*y+(8:ℤ)*z ∧ 0 ≤ (0:ℤ)*x+(-4:ℤ)*y+(4:ℤ)*z) ∧ 0 ≤ (0:ℤ)*x+(0:ℤ)*y+(-4:ℤ)*z
              omega
      · simp only [h6,if_false]
        by_cases h8:0 ≤ (-1:ℤ)*x+(-1:ℤ)*y+(0:ℤ)*z
        · simp only [h8,if_true]
          by_cases h10:0 ≤ (-1:ℤ)*x+(-1:ℤ)*y+(-1:ℤ)*z
          · simp only [h10,if_true]
            by_cases h12:0 ≤ (-2:ℤ)*x+(-1:ℤ)*y+(-1:ℤ)*z
            · simp only [h12,if_true]
              by_cases h14:0 ≤ (-2:ℤ)*x+(-1:ℤ)*y+(-3:ℤ)*z
              · simp only [h14,if_true]
                simp only [hasPoint,Bool.and_eq_true,decide_eq_true_eq]
                change (0 ≤ (-8:ℤ)*x+(-4:ℤ)*y+(-12:ℤ)*z ∧ 0 ≤ (4:ℤ)*x+(0:ℤ)*y+(0:ℤ)*z) ∧ 0 ≤ (0:ℤ)*x+(0:ℤ)*y+(4:ℤ)*z
                omega
              · simp only [h14,if_false]
                simp only [hasPoint,Bool.and_eq_true,decide_eq_true_eq]
                change (0 ≤ (4:ℤ)*x+(2:ℤ)*y+(6:ℤ)*z ∧ 0 ≤ (-4:ℤ)*x+(-2:ℤ)*y+(-2:ℤ)*z) ∧ 0 ≤ (4:ℤ)*x+(0:ℤ)*y+(0:ℤ)*z
                omega
            · simp only [h12,if_false]
              by_cases h14:0 ≤ (-2:ℤ)*x+(-1:ℤ)*y+(1:ℤ)*z
              · simp only [h14,if_true]
                simp only [hasPoint,Bool.and_eq_true,decide_eq_true_eq]
                change (0 ≤ (-4:ℤ)*x+(-2:ℤ)*y+(2:ℤ)*z ∧ 0 ≤ (-4:ℤ)*x+(-4:ℤ)*y+(-4:ℤ)*z) ∧ 0 ≤ (4:ℤ)*x+(2:ℤ)*y+(2:ℤ)*z
                omega
              · simp only [h14,if_false]
                simp only [hasPoint,Bool.and_eq_true,decide_eq_true_eq]
                change (0 ≤ (-4:ℤ)*x+(-4:ℤ)*y+(-4:ℤ)*z ∧ 0 ≤ (8:ℤ)*x+(4:ℤ)*y+(-4:ℤ)*z) ∧ 0 ≤ (0:ℤ)*x+(0:ℤ)*y+(4:ℤ)*z
                omega
          · simp only [h10,if_false]
            by_cases h12:0 ≤ (0:ℤ)*x+(-1:ℤ)*y+(-1:ℤ)*z
            · simp only [h12,if_true]
              by_cases h14:0 ≤ (-2:ℤ)*x+(-1:ℤ)*y+(1:ℤ)*z
              · simp only [h14,if_true]
                simp only [hasPoint,Bool.and_eq_true,decide_eq_true_eq]
                change (0 ≤ (-4:ℤ)*x+(-2:ℤ)*y+(2:ℤ)*z ∧ 0 ≤ (0:ℤ)*x+(-2:ℤ)*y+(-2:ℤ)*z) ∧ 0 ≤ (4:ℤ)*x+(4:ℤ)*y+(4:ℤ)*z
                omega
              · simp only [h14,if_false]
                simp only [hasPoint,Bool.and_eq_true,decide_eq_true_eq]
                change (0 ≤ (4:ℤ)*x+(4:ℤ)*y+(4:ℤ)*z ∧ 0 ≤ (-4:ℤ)*x+(-4:ℤ)*y+(0:ℤ)*z) ∧ 0 ≤ (8:ℤ)*x+(4:ℤ)*y+(-4:ℤ)*z
                omega
            · simp only [h12,if_false]
              by_cases h14:0 ≤ (-2:ℤ)*x+(-3:ℤ)*y+(-1:ℤ)*z
              · simp only [h14,if_true]
                simp only [hasPoint,Bool.and_eq_true,decide_eq_true_eq]
                change (0 ≤ (-4:ℤ)*x+(-6:ℤ)*y+(-2:ℤ)*z ∧ 0 ≤ (4:ℤ)*x+(0:ℤ)*y+(0:ℤ)*z) ∧ 0 ≤ (0:ℤ)*x+(2:ℤ)*y+(2:ℤ)*z
                omega
              · simp only [h14,if_false]
                simp only [hasPoint,Bool.and_eq_true,decide_eq_true_eq]
                change (0 ≤ (-4:ℤ)*x+(-4:ℤ)*y+(0:ℤ)*z ∧ 0 ≤ (4:ℤ)*x+(0:ℤ)*y+(0:ℤ)*z) ∧ 0 ≤ (8:ℤ)*x+(12:ℤ)*y+(4:ℤ)*z
                omega
        · simp only [h8,if_false]
          by_cases h10:0 ≤ (0:ℤ)*x+(-1:ℤ)*y+(0:ℤ)*z
          · simp only [h10,if_true]
            by_cases h12:0 ≤ (-1:ℤ)*x+(0:ℤ)*y+(1:ℤ)*z
            · simp only [h12,if_true]
              simp only [hasPoint,Bool.and_eq_true,decide_eq_true_eq]
              change (0 ≤ (0:ℤ)*x+(-4:ℤ)*y+(0:ℤ)*z ∧ 0 ≤ (4:ℤ)*x+(4:ℤ)*y+(0:ℤ)*z) ∧ 0 ≤ (-4:ℤ)*x+(0:ℤ)*y+(4:ℤ)*z
              omega
            · simp only [h12,if_false]
              by_cases h14:0 ≤ (-1:ℤ)*x+(-2:ℤ)*y+(-1:ℤ)*z
              · simp only [h14,if_true]
                simp only [hasPoint,Bool.and_eq_true,decide_eq_true_eq]
                change (0 ≤ (0:ℤ)*x+(0:ℤ)*y+(4:ℤ)*z ∧ 0 ≤ (-4:ℤ)*x+(-8:ℤ)*y+(-4:ℤ)*z) ∧ 0 ≤ (4:ℤ)*x+(4:ℤ)*y+(0:ℤ)*z
                omega
              · simp only [h14,if_false]
                by_cases h16:0 ≤ (-1:ℤ)*x+(-2:ℤ)*y+(1:ℤ)*z
                · simp only [h16,if_true]
                  simp only [hasPoint,Bool.and_eq_true,decide_eq_true_eq]
                  change (0 ≤ (-2:ℤ)*x+(-4:ℤ)*y+(2:ℤ)*z ∧ 0 ≤ (2:ℤ)*x+(0:ℤ)*y+(-2:ℤ)*z) ∧ 0 ≤ (2:ℤ)*x+(4:ℤ)*y+(2:ℤ)*z
                  omega
                · simp only [h16,if_false]
                  simp only [hasPoint,Bool.and_eq_true,decide_eq_true_eq]
                  change (0 ≤ (4:ℤ)*x+(8:ℤ)*y+(-4:ℤ)*z ∧ 0 ≤ (0:ℤ)*x+(0:ℤ)*y+(4:ℤ)*z) ∧ 0 ≤ (0:ℤ)*x+(-4:ℤ)*y+(0:ℤ)*z
                  omega
          · simp only [h10,if_false]
            by_cases h12:0 ≤ (-1:ℤ)*x+(1:ℤ)*y+(1:ℤ)*z
            · simp only [h12,if_true]
              by_cases h14:0 ≤ (-1:ℤ)*x+(-3:ℤ)*y+(1:ℤ)*z
              · simp only [h14,if_true]
                simp only [hasPoint,Bool.and_eq_true,decide_eq_true_eq]
                change (0 ≤ (0:ℤ)*x+(4:ℤ)*y+(0:ℤ)*z ∧ 0 ≤ (-4:ℤ)*x+(-12:ℤ)*y+(4:ℤ)*z) ∧ 0 ≤ (4:ℤ)*x+(0:ℤ)*y+(0:ℤ)*z
                omega
              · simp only [h14,if_false]
                by_cases h16:0 ≤ (-1:ℤ)*x+(3:ℤ)*y+(-1:ℤ)*z
                · simp only [h16,if_true]
                  simp only [hasPoint,Bool.and_eq_true,decide_eq_true_eq]
                  change (0 ≤ (0:ℤ)*x+(-2:ℤ)*y+(2:ℤ)*z ∧ 0 ≤ (2:ℤ)*x+(0:ℤ)*y+(0:ℤ)*z) ∧ 0 ≤ (-2:ℤ)*x+(6:ℤ)*y+(-2:ℤ)*z
                  omega
                · simp only [h16,if_false]
                  simp only [hasPoint,Bool.and_eq_true,decide_eq_true_eq]
                  change (0 ≤ (-1:ℤ)*x+(1:ℤ)*y+(1:ℤ)*z ∧ 0 ≤ (2:ℤ)*x+(-6:ℤ)*y+(2:ℤ)*z) ∧ 0 ≤ (1:ℤ)*x+(3:ℤ)*y+(-1:ℤ)*z
                  omega
            · simp only [h12,if_false]
              simp only [hasPoint,Bool.and_eq_true,decide_eq_true_eq]
              change (0 ≤ (4:ℤ)*x+(-4:ℤ)*y+(-4:ℤ)*z ∧ 0 ≤ (0:ℤ)*x+(4:ℤ)*y+(0:ℤ)*z) ∧ 0 ≤ (0:ℤ)*x+(-4:ℤ)*y+(4:ℤ)*z
              omega
    · simp only [h4,if_false]
      by_cases h6:0 ≤ (0:ℤ)*x+(-1:ℤ)*y+(0:ℤ)*z
      · simp only [h6,if_true]
        by_cases h8:0 ≤ (-1:ℤ)*x+(0:ℤ)*y+(-1:ℤ)*z
        · simp only [h8,if_true]
          by_cases h10:0 ≤ (-1:ℤ)*x+(-1:ℤ)*y+(0:ℤ)*z
          · simp only [h10,if_true]
            by_cases h12:0 ≤ (-3:ℤ)*x+(-1:ℤ)*y+(-1:ℤ)*z
            · simp only [h12,if_true]
              by_cases h14:0 ≤ (-1:ℤ)*x+(-3:ℤ)*y+(1:ℤ)*z
              · simp only [h14,if_true]
                by_cases h16:0 ≤ (-3:ℤ)*x+(-3:ℤ)*y+(1:ℤ)*z
                · simp only [h16,if_true]
                  simp only [hasPoint,Bool.and_eq_true,decide_eq_true_eq]
                  change (0 ≤ (0:ℤ)*x+(2:ℤ)*y+(-2:ℤ)*z ∧ 0 ≤ (2:ℤ)*x+(0:ℤ)*y+(0:ℤ)*z) ∧ 0 ≤ (-6:ℤ)*x+(-6:ℤ)*y+(2:ℤ)*z
                  omega
                · simp only [h16,if_false]
                  simp only [hasPoint,Bool.and_eq_true,decide_eq_true_eq]
                  change (0 ≤ (-3:ℤ)*x+(-1:ℤ)*y+(-1:ℤ)*z ∧ 0 ≤ (6:ℤ)*x+(6:ℤ)*y+(-2:ℤ)*z) ∧ 0 ≤ (-1:ℤ)*x+(-3:ℤ)*y+(1:ℤ)*z
                  omega
              · simp only [h14,if_false]
                simp only [hasPoint,Bool.and_eq_true,decide_eq_true_eq]
                change (0 ≤ (-4:ℤ)*x+(-4:ℤ)*y+(0:ℤ)*z ∧ 0 ≤ (4:ℤ)*x+(12:ℤ)*y+(-4:ℤ)*z) ∧ 0 ≤ (4:ℤ)*x+(0:ℤ)*y+(0:ℤ)*z
                omega
            · simp only [h12,if_false]
              simp only [hasPoint,Bool.and_eq_true,decide_eq_true_eq]
              change (0 ≤ (-4:ℤ)*x+(-4:ℤ)*y+(0:ℤ)*z ∧ 0 ≤ (0:ℤ)*x+(4:ℤ)*y+(-4:ℤ)*z) ∧ 0 ≤ (12:ℤ)*x+(4:ℤ)*y+(4:ℤ)*z
              omega
          · simp only [h10,if_false]
            by_cases h12:0 ≤ (-2:ℤ)*x+(0:ℤ)*y+(-1:ℤ)*z
            · simp only [h12,if_true]
              simp only [hasPoint,Bool.and_eq_true,decide_eq_true_eq]
              change (0 ≤ (4:ℤ)*x+(4:ℤ)*y+(0:ℤ)*z ∧ 0 ≤ (0:ℤ)*x+(-4:ℤ)*y+(0:ℤ)*z) ∧ 0 ≤ (-8:ℤ)*x+(0:ℤ)*y+(-4:ℤ)*z
              omega
            · simp only [h12,if_false]
              by_cases h14:0 ≤ (0:ℤ)*x+(-2:ℤ)*y+(1:ℤ)*z
              · simp only [h14,if_true]
                simp only [hasPoint,Bool.and_eq_true,decide_eq_true_eq]
                change (0 ≤ (4:ℤ)*x+(4:ℤ)*y+(0:ℤ)*z ∧ 0 ≤ (0:ℤ)*x+(-8:ℤ)*y+(4:ℤ)*z) ∧ 0 ≤ (-4:ℤ)*x+(0:ℤ)*y+(-4:ℤ)*z
                omega
              · simp only [h14,if_false]
                by_cases h16:0 ≤ (-2:ℤ)*x+(-2:ℤ)*y+(-1:ℤ)*z
                · simp only [h16,if_true]
                  simp only [hasPoint,Bool.and_eq_true,decide_eq_true_eq]
                  change (0 ≤ (4:ℤ)*x+(0:ℤ)*y+(2:ℤ)*z ∧ 0 ≤ (-4:ℤ)*x+(-4:ℤ)*y+(-2:ℤ)*z) ∧ 0 ≤ (0:ℤ)*x+(4:ℤ)*y+(-2:ℤ)*z
                  omega
                · simp only [h16,if_false]
                  simp only [hasPoint,Bool.and_eq_true,decide_eq_true_eq]
                  change (0 ≤ (8:ℤ)*x+(8:ℤ)*y+(4:ℤ)*z ∧ 0 ≤ (0:ℤ)*x+(-4:ℤ)*y+(0:ℤ)*z) ∧ 0 ≤ (-4:ℤ)*x+(0:ℤ)*y+(-4:ℤ)*z
                  omega
        · simp only [h8,if_false]
          by_cases h10:0 ≤ (-1:ℤ)*x+(-1:ℤ)*y+(-1:ℤ)*z
          · simp only [h10,if_true]
            by_cases h12:0 ≤ (-1:ℤ)*x+(2:ℤ)*y+(-2:ℤ)*z
            · simp only [h12,if_true]
              simp only [hasPoint,Bool.and_eq_true,decide_eq_true_eq]
              change (0 ≤ (4:ℤ)*x+(0:ℤ)*y+(4:ℤ)*z ∧ 0 ≤ (-4:ℤ)*x+(-4:ℤ)*y+(-4:ℤ)*z) ∧ 0 ≤ (-4:ℤ)*x+(8:ℤ)*y+(-8:ℤ)*z
              omega
            · simp only [h12,if_false]
              by_cases h14:0 ≤ (-3:ℤ)*x+(-2:ℤ)*y+(-2:ℤ)*z
              · simp only [h14,if_true]
                simp only [hasPoint,Bool.and_eq_true,decide_eq_true_eq]
                change (0 ≤ (0:ℤ)*x+(4:ℤ)*y+(-4:ℤ)*z ∧ 0 ≤ (4:ℤ)*x+(0:ℤ)*y+(4:ℤ)*z) ∧ 0 ≤ (-12:ℤ)*x+(-8:ℤ)*y+(-8:ℤ)*z
                omega
              · simp only [h14,if_false]
                by_cases h16:0 ≤ (-3:ℤ)*x+(0:ℤ)*y+(-4:ℤ)*z
                · simp only [h16,if_true]
                  simp only [hasPoint,Bool.and_eq_true,decide_eq_true_eq]
                  change (0 ≤ (3:ℤ)*x+(2:ℤ)*y+(2:ℤ)*z ∧ 0 ≤ (1:ℤ)*x+(-2:ℤ)*y+(2:ℤ)*z) ∧ 0 ≤ (-6:ℤ)*x+(0:ℤ)*y+(-8:ℤ)*z
                  omega
                · simp only [h16,if_false]
                  simp only [hasPoint,Bool.and_eq_true,decide_eq_true_eq]
                  change (0 ≤ (0:ℤ)*x+(2:ℤ)*y+(-2:ℤ)*z ∧ 0 ≤ (6:ℤ)*x+(0:ℤ)*y+(8:ℤ)*z) ∧ 0 ≤ (-2:ℤ)*x+(-2:ℤ)*y+(-2:ℤ)*z
                  omega
          · simp only [h10,if_false]
            by_cases h12:0 ≤ (-1:ℤ)*x+(-4:ℤ)*y+(0:ℤ)*z
            · simp only [h12,if_true]
              simp only [hasPoint,Bool.and_eq_true,decide_eq_true_eq]
              change (0 ≤ (0:ℤ)*x+(2:ℤ)*y+(-2:ℤ)*z ∧ 0 ≤ (2:ℤ)*x+(2:ℤ)*y+(2:ℤ)*z) ∧ 0 ≤ (-2:ℤ)*x+(-8:ℤ)*y+(0:ℤ)*z
              omega
            · simp only [h12,if_false]
              by_cases h14:0 ≤ (-1:ℤ)*x+(-2:ℤ)*y+(-2:ℤ)*z
              · simp only [h14,if_true]
                by_cases h16:0 ≤ (-1:ℤ)*x+(2:ℤ)*y+(-2:ℤ)*z
                · simp only [h16,if_true]
                  simp only [hasPoint,Bool.and_eq_true,decide_eq_true_eq]
                  change (0 ≤ (0:ℤ)*x+(-4:ℤ)*y+(0:ℤ)*z ∧ 0 ≤ (-4:ℤ)*x+(8:ℤ)*y+(-8:ℤ)*z) ∧ 0 ≤ (4:ℤ)*x+(4:ℤ)*y+(4:ℤ)*z
                  omega
                · simp only [h16,if_false]
                  simp only [hasPoint,Bool.and_eq_true,decide_eq_true_eq]
                  change (0 ≤ (-1:ℤ)*x+(-2:ℤ)*y+(-2:ℤ)*z ∧ 0 ≤ (2:ℤ)*x+(8:ℤ)*y+(0:ℤ)*z) ∧ 0 ≤ (1:ℤ)*x+(-2:ℤ)*y+(2:ℤ)*z
                  omega
              · simp only [h14,if_false]
                simp only [hasPoint,Bool.and_eq_true,decide_eq_true_eq]
                change (0 ≤ (0:ℤ)*x+(4:ℤ)*y+(-4:ℤ)*z ∧ 0 ≤ (4:ℤ)*x+(8:ℤ)*y+(8:ℤ)*z) ∧ 0 ≤ (0:ℤ)*x+(-4:ℤ)*y+(0:ℤ)*z
                omega
      · simp only [h6,if_false]
        by_cases h8:0 ≤ (-1:ℤ)*x+(0:ℤ)*y+(-1:ℤ)*z
        · simp only [h8,if_true]
          by_cases h10:0 ≤ (-1:ℤ)*x+(-1:ℤ)*y+(-1:ℤ)*z
          · simp only [h10,if_true]
            by_cases h12:0 ≤ (-2:ℤ)*x+(1:ℤ)*y+(-1:ℤ)*z
            · simp only [h12,if_true]
              by_cases h14:0 ≤ (0:ℤ)*x+(-3:ℤ)*y+(-1:ℤ)*z
              · simp only [h14,if_true]
                by_cases h16:0 ≤ (-2:ℤ)*x+(-3:ℤ)*y+(-1:ℤ)*z
                · simp only [h16,if_true]
                  simp only [hasPoint,Bool.and_eq_true,decide_eq_true_eq]
                  change (0 ≤ (0:ℤ)*x+(4:ℤ)*y+(0:ℤ)*z ∧ 0 ≤ (4:ℤ)*x+(0:ℤ)*y+(0:ℤ)*z) ∧ 0 ≤ (-8:ℤ)*x+(-12:ℤ)*y+(-4:ℤ)*z
                  omega
                · simp only [h16,if_false]
                  simp only [hasPoint,Bool.and_eq_true,decide_eq_true_eq]
                  change (0 ≤ (2:ℤ)*x+(3:ℤ)*y+(1:ℤ)*z ∧ 0 ≤ (0:ℤ)*x+(-6:ℤ)*y+(-2:ℤ)*z) ∧ 0 ≤ (-2:ℤ)*x+(1:ℤ)*y+(-1:ℤ)*z
                  omega
              · simp only [h14,if_false]
                simp only [hasPoint,Bool.and_eq_true,decide_eq_true_eq]
                change (0 ≤ (2:ℤ)*x+(0:ℤ)*y+(0:ℤ)*z ∧ 0 ≤ (-2:ℤ)*x+(-2:ℤ)*y+(-2:ℤ)*z) ∧ 0 ≤ (0:ℤ)*x+(6:ℤ)*y+(2:ℤ)*z
                omega
            · simp only [h12,if_false]
              simp only [hasPoint,Bool.and_eq_true,decide_eq_true_eq]
              change (0 ≤ (0:ℤ)*x+(4:ℤ)*y+(0:ℤ)*z ∧ 0 ≤ (8:ℤ)*x+(-4:ℤ)*y+(4:ℤ)*z) ∧ 0 ≤ (-4:ℤ)*x+(-4:ℤ)*y+(-4:ℤ)*z
              omega
          · simp only [h10,if_false]
            by_cases h12:0 ≤ (-2:ℤ)*x+(1:ℤ)*y+(-1:ℤ)*z
            · simp only [h12,if_true]
              by_cases h14:0 ≤ (-2:ℤ)*x+(-1:ℤ)*y+(-3:ℤ)*z
              · simp only [h14,if_true]
                by_cases h16:0 ≤ (-4:ℤ)*x+(-1:ℤ)*y+(-3:ℤ)*z
                · simp only [h16,if_true]
                  simp only [hasPoint,Bool.and_eq_true,decide_eq_true_eq]
                  change (0 ≤ (2:ℤ)*x+(0:ℤ)*y+(0:ℤ)*z ∧ 0 ≤ (-8:ℤ)*x+(-2:ℤ)*y+(-6:ℤ)*z) ∧ 0 ≤ (2:ℤ)*x+(2:ℤ)*y+(2:ℤ)*z
                  omega
                · simp only [h16,if_false]
                  simp only [hasPoint,Bool.and_eq_true,decide_eq_true_eq]
                  change (0 ≤ (-2:ℤ)*x+(-1:ℤ)*y+(-3:ℤ)*z ∧ 0 ≤ (-2:ℤ)*x+(1:ℤ)*y+(-1:ℤ)*z) ∧ 0 ≤ (8:ℤ)*x+(2:ℤ)*y+(6:ℤ)*z
                  omega
              · simp only [h14,if_false]
                simp only [hasPoint,Bool.and_eq_true,decide_eq_true_eq]
                change (0 ≤ (4:ℤ)*x+(0:ℤ)*y+(0:ℤ)*z ∧ 0 ≤ (-4:ℤ)*x+(0:ℤ)*y+(-4:ℤ)*z) ∧ 0 ≤ (8:ℤ)*x+(4:ℤ)*y+(12:ℤ)*z
                omega
            · simp only [h12,if_false]
              simp only [hasPoint,Bool.and_eq_true,decide_eq_true_eq]
              change (0 ≤ (-4:ℤ)*x+(0:ℤ)*y+(-4:ℤ)*z ∧ 0 ≤ (4:ℤ)*x+(4:ℤ)*y+(4:ℤ)*z) ∧ 0 ≤ (8:ℤ)*x+(-4:ℤ)*y+(4:ℤ)*z
              omega
        · simp only [h8,if_false]
          by_cases h10:0 ≤ (0:ℤ)*x+(0:ℤ)*y+(-1:ℤ)*z
          · simp only [h10,if_true]
            by_cases h12:0 ≤ (-1:ℤ)*x+(1:ℤ)*y+(0:ℤ)*z
            · simp only [h12,if_true]
              simp only [hasPoint,Bool.and_eq_true,decide_eq_true_eq]
              change (0 ≤ (0:ℤ)*x+(0:ℤ)*y+(-4:ℤ)*z ∧ 0 ≤ (-4:ℤ)*x+(4:ℤ)*y+(0:ℤ)*z) ∧ 0 ≤ (4:ℤ)*x+(0:ℤ)*y+(4:ℤ)*z
              omega
            · simp only [h12,if_false]
              by_cases h14:0 ≤ (-1:ℤ)*x+(-1:ℤ)*y+(-2:ℤ)*z
              · simp only [h14,if_true]
                simp only [hasPoint,Bool.and_eq_true,decide_eq_true_eq]
                change (0 ≤ (4:ℤ)*x+(0:ℤ)*y+(4:ℤ)*z ∧ 0 ≤ (-4:ℤ)*x+(-4:ℤ)*y+(-8:ℤ)*z) ∧ 0 ≤ (0:ℤ)*x+(4:ℤ)*y+(0:ℤ)*z
                omega
              · simp only [h14,if_false]
                by_cases h16:0 ≤ (-1:ℤ)*x+(1:ℤ)*y+(-2:ℤ)*z
                · simp only [h16,if_true]
                  simp only [hasPoint,Bool.and_eq_true,decide_eq_true_eq]
                  change (0 ≤ (2:ℤ)*x+(-2:ℤ)*y+(0:ℤ)*z ∧ 0 ≤ (-2:ℤ)*x+(2:ℤ)*y+(-4:ℤ)*z) ∧ 0 ≤ (2:ℤ)*x+(2:ℤ)*y+(4:ℤ)*z
                  omega
                · simp only [h16,if_false]
                  simp only [hasPoint,Bool.and_eq_true,decide_eq_true_eq]
                  change (0 ≤ (0:ℤ)*x+(0:ℤ)*y+(-4:ℤ)*z ∧ 0 ≤ (0:ℤ)*x+(4:ℤ)*y+(0:ℤ)*z) ∧ 0 ≤ (4:ℤ)*x+(-4:ℤ)*y+(8:ℤ)*z
                  omega
          · simp only [h10,if_false]
            by_cases h12:0 ≤ (-1:ℤ)*x+(1:ℤ)*y+(-1:ℤ)*z
            · simp only [h12,if_true]
              by_cases h14:0 ≤ (-1:ℤ)*x+(1:ℤ)*y+(-3:ℤ)*z
              · simp only [h14,if_true]
                simp only [hasPoint,Bool.and_eq_true,decide_eq_true_eq]
                change (0 ≤ (-4:ℤ)*x+(4:ℤ)*y+(-12:ℤ)*z ∧ 0 ≤ (0:ℤ)*x+(0:ℤ)*y+(4:ℤ)*z) ∧ 0 ≤ (4:ℤ)*x+(0:ℤ)*y+(0:ℤ)*z
                omega
              · simp only [h14,if_false]
                simp only [hasPoint,Bool.and_eq_true,decide_eq_true_eq]
                change (0 ≤ (2:ℤ)*x+(-2:ℤ)*y+(6:ℤ)*z ∧ 0 ≤ (4:ℤ)*x+(0:ℤ)*y+(0:ℤ)*z) ∧ 0 ≤ (-2:ℤ)*x+(2:ℤ)*y+(-2:ℤ)*z
                omega
            · simp only [h12,if_false]
              by_cases h14:0 ≤ (-1:ℤ)*x+(1:ℤ)*y+(1:ℤ)*z
              · simp only [h14,if_true]
                simp only [hasPoint,Bool.and_eq_true,decide_eq_true_eq]
                change (0 ≤ (-2:ℤ)*x+(2:ℤ)*y+(2:ℤ)*z ∧ 0 ≤ (2:ℤ)*x+(-2:ℤ)*y+(2:ℤ)*z) ∧ 0 ≤ (0:ℤ)*x+(4:ℤ)*y+(-4:ℤ)*z
                omega
              · simp only [h14,if_false]
                simp only [hasPoint,Bool.and_eq_true,decide_eq_true_eq]
                change (0 ≤ (0:ℤ)*x+(4:ℤ)*y+(-4:ℤ)*z ∧ 0 ≤ (0:ℤ)*x+(0:ℤ)*y+(4:ℤ)*z) ∧ 0 ≤ (4:ℤ)*x+(-4:ℤ)*y+(-4:ℤ)*z
                omega
end OpenMath.A299896.FastChart
namespace OpenMath.A299896.BarHistogram
open BarData
def residueMasks:Array ℕ:=#[
  0x1,0x40000000001,0x1,0x1,0x1,0x1,0x1,0x1,
  0x1,0x1,0x1,0x40000000001,0x1,0x1,0x1,0x1,
  0x1,0x1,0x1,0x40000000001,0x1,0x1,0x1,0x1,
  0x1,0x1,0x1,0x1,0x1,0x1,0x40000000001,0x1,
  0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x10400000401,
  0x200000408000001,0x10400000401,0x40010040000001,0x10400000401,0x200000408000001,0x1,0x10400000401,0x40010040000001,
  0x10400000401,0x200000408000001,0x10400000401,0x40010040000001,0x10400000401,0x200000408000001,0x40010040000001,0x10400000401,
  0x1,0x40000000001,0x1,0x1,0x1,0x1,0x1,0x400000001,
  0x10000000001,0x1,0x1,0x1,0x1,0x1,0x1,0x1,
  0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1,
  0x1,0x40000000001,0x1,0x400000001,0x10000000001,0x400000001,0x10000000001,0x10400000401,
  0x40010040000001,0x10400000401,0x200000408000001,0x1,0x1,0x1,0x40000000001,0x1,
  0x10400000401,0x40010040000001,0x1,0x200000408000001,0x10400000401,0x1,0x10400000401,0x200000408000001,
  0x1,0x10400000401,0x40010040000001,0x1,0x1,0x1,0x40000000001,0x1,
  0x10000000001,0x400000001,0x10000000001,0x400000001,0x10000000001,0x400000001,0x10000000001,0x400000001,
  0x1,0x10400000401,0x40010040000001,0x1,0x40010040000001,0x10400000401,0x200000408000001,0x10400000401
]
def residue (c:Fin 128) (x y z:ℕ):Bool:=
  (residueMasks[c.val]!).testBit (16*(x%4)+4*(y%4)+z%4)
def congruentVector (v:Vec):Bool:=decide (v.1 % 4=0 ∧ v.2.1 % 4=0 ∧ v.2.2 % 4=0)
def combine (c:Fin 128) (x y z:ℕ):Vec:=
  (x:ℤ) • ray (activeRay c 0)+(y:ℤ) • ray (activeRay c 1)+(z:ℤ) • ray (activeRay c 2)
private theorem reduce_linear (a b c:ℤ) (x y z:ℕ) :
    (((x%4:ℕ):ℤ)*a+((y%4:ℕ):ℤ)*b+((z%4:ℕ):ℤ)*c) % 4 =
    ((x:ℤ)*a+(y:ℤ)*b+(z:ℤ)*c) % 4:=by
  push_cast
  exact (((Int.mod_modEq (x:ℤ) 4).mul_right a).add
    ((Int.mod_modEq (y:ℤ) 4).mul_right b)).add ((Int.mod_modEq (z:ℤ) 4).mul_right c)
private theorem reduce_vector (c:Fin 128) (x y z:ℕ) :
    congruentVector (combine c (x%4) (y%4) (z%4))=congruentVector (combine c x y z):=by
  simp only [congruentVector,combine,Prod.fst_add,Prod.snd_add,
    Prod.smul_fst,Prod.smul_snd]
  simp only [zsmul_eq_mul,Int.cast_id,reduce_linear]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem mask_table:∀ (c:Fin 128) (x y z:Fin 4),
    residue c x.val y.val z.val=congruentVector (combine c x.val y.val z.val):=by
  decide +kernel
theorem residue_eq (c:Fin 128) (x y z:ℕ) :
    residue c x y z=congruentVector (combine c x y z):=by
  have h:=mask_table c ⟨x%4,Nat.mod_lt _ (by decide)⟩
    ⟨y%4,Nat.mod_lt _ (by decide)⟩ ⟨z%4,Nat.mod_lt _ (by decide)⟩
  rw [← reduce_vector]
  simpa only [residue,Nat.mod_mod] using h
theorem correct_residue (u:Code) (h:correct FastChart.locate u=true) :
    residue u.1 u.2.1.val u.2.2.1.val u.2.2.2.val=true:=by
  obtain ⟨h0,h1,h2,_⟩:=(correct_iff _ _).mp h
  have he:=reconstruct u.1 (decode u)
  rw [h0,h1,h2] at he
  rw [residue_eq]
  change congruentVector (combine u.1 u.2.1.val u.2.2.1.val u.2.2.2.val)=true
  unfold combine
  rw [← he]
  rcases decode u with ⟨x,y,z⟩
  simp [congruentVector]
def integralCheck (u:Code):Bool:=
  residue u.1 u.2.1.val u.2.2.1.val u.2.2.2.val && correct FastChart.locate u
theorem integralCheck_eq (u:Code):integralCheck u=correct FastChart.locate u:=by
  by_cases h:correct FastChart.locate u=true
  · simp [integralCheck,h,correct_residue u h]
  · simp [integralCheck,Bool.eq_false_of_not_eq_true h]
end OpenMath.A299896.BarHistogram
namespace OpenMath.A299896.BarHistogram
open BarData GeneratingFunction
set_option maxRecDepth 16384 in
def groupOf:List ℕ → Fin 18
  | []=>0
  | [8]=>1
  | [8,14]=>2
  | [8,14,14]=>3
  | [8,14,26]=>4
  | [8,26]=>5
  | [12]=>6
  | [12,14]=>7
  | [12,14,26]=>8
  | [12,26]=>9
  | [12,26,26]=>10
  | [14]=>11
  | [14,14]=>12
  | [14,14,14]=>13
  | [14,26]=>14
  | [14,26,26]=>15
  | [26]=>16
  | [26,26]=>17
  | _=>0
set_option maxRecDepth 16384 in
def raysFor (c:Fin 128) (b₀ b₁ b₂:Bool):List (Fin 66):=
  (((List.finRange 3).filter (fun j=>pick (b₀,b₁,b₂) j)).map
    (activeRay c)).insertionSort (fun i j=>BarData.length i ≤ BarData.length j)
set_option maxRecDepth 16384 in
theorem freeRays_eq (c:Fin 128) (p:Vec):freeRays c p =
    raysFor c (decide (4 < dot (row4 c 0) p)) (decide (4 < dot (row4 c 1) p))
      (decide (4 < dot (row4 c 2) p)):=by
  have h:(fun j=>pick (decide (4 < dot (row4 c 0) p),decide (4 < dot (row4 c 1) p),
      decide (4 < dot (row4 c 2) p)) j)=fun j=>decide (4 < dot (row4 c j) p):=by
    funext j
    fin_cases j <;> rfl
  simp only [freeRays,raysFor,h]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem groups_complete:∀ (c:Fin 128) (b₀ b₁ b₂:Bool),
    let ws:=(raysFor c b₀ b₁ b₂).map BarData.length
    (histogramGroups.get (groupOf ws)).1=ws:=by decide +kernel
set_option maxRecDepth 16384 in
def labelAt (c:Fin 128) (p:Vec):Fin 18:=
  groupOf ((freeRays c p).map BarData.length)
set_option maxRecDepth 16384 in
theorem labelAt_weights (c:Fin 128) (p:Vec) :
    (freeRays c p).map BarData.length=(histogramGroups.get (labelAt c p)).1:=by
  unfold labelAt
  rw [freeRays_eq]
  exact (groups_complete _ _ _ _).symm
set_option maxRecDepth 16384 in
def kind (u:Code):Fin 18:=
  groupOf ((raysFor u.1 (decide (4 < u.2.1.val)) (decide (4 < u.2.2.1.val))
    (decide (4 < u.2.2.2.val))).map BarData.length)
set_option maxRecDepth 16384 in
theorem kind_valid (u:Valid FastChart.locate) :
    kind u.val=labelAt u.val.1 (decode u.val):=by
  obtain ⟨h0,h1,h2,_⟩:=(correct_iff _ _).mp u.property
  simp [kind,labelAt,freeRays_eq,h0,h1,h2]
set_option maxRecDepth 16384 in
def tag (u:Code):ℕ:=(kind u).val*131072+BarTable.anchorCode (decode u)
set_option maxRecDepth 16384 in
def ledger (c:Fin 128):List ℕ:=
  (List.ofFn fun x:Fin 9=>(List.ofFn fun y:Fin 9=>
    (List.ofFn fun z:Fin 9=>
      let u:Code:=(c,x,y,z)
      if integralCheck u then [tag u] else []).flatten).flatten).flatten
set_option maxRecDepth 16384 in
theorem ledger_sum (c:Fin 128) (f:ℕ → ℕ) :
    ((ledger c).map f).sum=∑ d:Digits,
      if correct FastChart.locate (c,d) then f (tag (c,d)) else 0:=by
  simp only [ledger,List.map_flatten,List.map_ofFn,List.sum_flatten,List.sum_ofFn,
    Fintype.sum_prod_type,Function.comp_apply,integralCheck_eq]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro z _
  split <;> simp
set_option maxRecDepth 16384 in
theorem sum_ledger (f:ℕ → ℕ) :
    ∑ u:Valid FastChart.locate,f (tag u.val)=∑ c:Fin 128,((ledger c).map f).sum:=by
  simp_rw [ledger_sum]
  let t (u:Code):=if correct FastChart.locate u then f (tag u) else 0
  change _=∑ c,∑ d,t (c,d)
  rw [← Fintype.sum_prod_type t]
  change _=∑ u:Code,if correct FastChart.locate u then f (tag u) else 0
  rw [← Finset.sum_filter]
  symm
  exact Finset.sum_subtype _ (by intro i; simp) (fun u=>f (tag u))
end OpenMath.A299896.BarHistogram
namespace OpenMath.A299896.PackedHistogram
private theorem ofDigits_ofFn {n:ℕ} (B:ℕ) (f:Fin n → ℕ) :
    Nat.ofDigits B (List.ofFn f)=∑ i:Fin n,f i*B ^ i.val:=by
  induction n with
  | zero=>simp
  | succ n ih=>
    rw [List.ofFn_succ,Nat.ofDigits_cons,Fin.sum_univ_succ,ih]
    simp only [Fin.val_zero,pow_zero,mul_one,Fin.val_succ,pow_succ,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring
private theorem counts_on_of_packed {A:Type*} {N:ℕ} (s:Finset A)
    (key:A → Fin N) (expected:Fin N → ℕ) (B:ℕ)
    (hb:1 < B) (hsize:s.card < B) (hsmall:∀ k,expected k < B)
    (heval:∑ a ∈ s,B ^ (key a).val=∑ k:Fin N,expected k*B ^ k.val) (k:Fin N) :
    (s.filter fun a=>key a=k).card=expected k:=by
  let count (j:Fin N):=(s.filter fun a=>key a=j).card
  have count_lt (j:Fin N):count j < B:=
    lt_of_le_of_lt (Finset.card_le_card (Finset.filter_subset _ _)) hsize
  have grouped:∑ j,count j*B ^ j.val=∑ a ∈ s,B ^ (key a).val:=by
    rw [← Finset.sum_fiberwise s key (fun a=>B ^ (key a).val)]
    apply Finset.sum_congr rfl
    intro j _
    calc
      count j*B ^ j.val=∑ _a ∈ s.filter (fun a=>key a=j),B ^ j.val:=by
        simp [count]
      _=_:=by
        apply Finset.sum_congr rfl
        intro a ha
        rw [(Finset.mem_filter.mp ha).2]
  have lists:List.ofFn count=List.ofFn expected:=by
    apply Nat.ofDigits_inj_of_len_eq hb (by simp)
    · simpa only [List.forall_mem_ofFn_iff] using count_lt
    · simpa only [List.forall_mem_ofFn_iff] using hsmall
    · simpa only [ofDigits_ofFn] using grouped.trans heval
  exact congrFun (List.ofFn_inj.mp lists) k
theorem counts_of_packed {A:Type*} [Fintype A] {N:ℕ}
    (key:A → Fin N) (expected:Fin N → ℕ) (B:ℕ)
    (hb:1 < B) (hsize:Fintype.card A < B) (hsmall:∀ k,expected k < B)
    (heval:∑ a,B ^ (key a).val=∑ k:Fin N,expected k*B ^ k.val) (k:Fin N) :
    (Finset.univ.filter fun a=>key a=k).card=expected k:=
  counts_on_of_packed Finset.univ key expected B hb hsize hsmall heval k
theorem binned_counts_of_packed {A:Type*} [Fintype A] {G N:ℕ}
    (g:A → Fin G) (d:A → Fin N) (expected:Fin G → Fin N → ℕ) (B:ℕ)
    (hb:1 < B) (hsize:Fintype.card A < B) (hsmall:∀ j k,expected j k < B)
    (heval:∀ j,∑ a ∈ Finset.univ.filter (fun a=>g a=j),B ^ (d a).val =
      ∑ k:Fin N,expected j k*B ^ k.val) (j:Fin G) (k:Fin N) :
    (Finset.univ.filter fun a=>g a=j ∧ d a=k).card=expected j k:=by
  have hcard:=lt_of_le_of_lt (Finset.card_le_card
    (Finset.filter_subset (fun a=>g a=j) Finset.univ)) hsize
  simpa only [Finset.filter_filter] using counts_on_of_packed _ d (expected j) B hb
    hcard (hsmall j) (heval j) k
end OpenMath.A299896.PackedHistogram
namespace OpenMath.A299896.BarHistogramWeights
open BarTable
def distFromCode (code:ℕ) (s:Fin 48):ℕ:=
  (code >>> 9)+(((offsets[code % 512]?.getD 0) >>> (4*s.val)) % 16)
theorem anchorDist_eq (p:BarData.Vec) (s:Fin 48) :
    anchorDist p s=distFromCode (anchorCode p) s:=rfl
private def masses:Array ℕ:=
  #[0x30,0x500000d00001800002000002000001,0x240000300000600000c00002400003000006,
    0x240000300000600001000002400003000004,0x180000300000900000c00001800003000009,0x180000300000900000c00001800004000007,
    0x180000300000900000c00001800004000007,0x180000300000900000c00001800004000007,0x20000100000200000500001000002000006000006,
    0x600001c0000280000600001000002000004000003,0x600001c0000280000600001000002000004000003,0x60000200000300000600001200002000003000002,
    0x10000040000180000300000900000c00001800004000004,0x10000040000180000400000700000c00001800004000004,0x10000080000180000300000700001000001800003000004,
    0x10000080000200000300000700000c00001800003000004,0x100000800001c0000380000700001200001800002000003,0x100000800001c0000380000700001200001800002000003,
    0x10000080000200000400000700001400001800001000002,0x80000180000300000800001000001800003000004,0x800001c0000300000800000e00001800003000004,
    0x800001c0000300000800000e00001800003000004,0x20000100000200000500001000002000006000006,0x600001c0000280000600001000002000004000003,
    0x600001c0000280000600001000002000004000003,0x60000200000300000600001200002000003000002,0x10000040000180000300000900000c00001800004000004,
    0x10000040000180000400000700000c00001800004000004,0x10000080000180000300000700001000001800003000004,0x100000800001c0000380000700001200001800002000003,
    0x10000080000200000300000700000c00001800003000004,0x100000800001c0000380000700001200001800002000003,0x10000080000200000400000700001400001800001000002,
    0x80000180000300000800001000001800003000004,0x800001c0000300000800000e00001800003000004,0x800001c0000300000800000e00001800003000004,
    0x40000100000200000800001000002800004800003,0x40000100000200000800001000002800004800003,0x40000200000400000a00000c00001800002800003,
    0x80000200000380000a00000c00001800002800002,0x80000200000380000a00000c00001800002800002,0x80000180000300000800001000001800003000004,
    0x80000180000300000800001000001c00003800002,0xc0000180000280000800001000001c00003000002,0x80000180000300000800001000001c00003800002,
    0xc0000180000280000800001000001c00003000002,0x100000a00001c0000400000900000c00001000002800003,0x10000060000140000400000800000e00001c00003000003,
    0x10000060000180000480000a00000e00001000002800003,0x10000080000200000400000900000c00001000002800003,0x10000060000180000400000900000c00001c00003000002,
    0x100000a00001c0000400000900000e00001000002800002,0x100000c0000200000400000800000c00001000002800002,0x100000e00001c0000380000900000e00001000002000002,
    0x10000100000200000380000800000c00001000002000002,0x100000a00001c0000400000900000c00001000002800003,0x10000060000140000400000800000e00001c00003000003,
    0x10000060000180000480000a00000e00001000002800003,0x10000080000200000400000900000c00001000002800003,0x100000a00001c0000400000900000e00001000002800002,
    0x10000060000180000400000900000c00001c00003000002,0x100000c0000200000400000800000c00001000002800002,0x100000e00001c0000380000900000e00001000002000002,
    0x10000100000200000380000800000c00001000002000002,0x200000c0000280000500000600000800001000002000002,0x100000a0000280000500000700000a00001000002000002,
    0x200000c0000280000480000700000800001000002000002,0x20000100000280000480000600000800001000002000001,0x100000a0000280000500000700000a00001000002000002,
    0x200000c0000280000480000700000800001000002000002,0x20000100000280000480000600000800001000002000001,0x80000180000400000700000c00002000003000003,
    0xc00001c0000380000700000c00001c00002800003,0xc0000200000380000700000e00001800002800002,0xc00001c0000380000700000c00001c00002800003,
    0x100000200000300000700000c00001800002000003,0xc0000200000380000700000e00001800002800002,0x600001c0000280000600001000002000004000003,
    0x600001c0000280000600001000002000004000003,0x60000200000300000600001200002000003000002,0x80000180000300000800001000001800003000004,
    0x800001c0000300000800000e00001800003000004,0x800001c0000300000800000e00001800003000004,0x80000200000300000800000c00001800003000004,
    0x20000100000200000500001000002000006000006,0x10000080000180000300000700001000001800003000004,0x100000800001c0000380000700001200001800002000003,
    0x100000800001c0000380000700001200001800002000003,0x10000080000200000400000700001400001800001000002,0x10000040000180000300000900000c00001800004000004,
    0x10000040000180000400000700000c00001800004000004,0x10000080000200000300000700000c00001800003000004,0x40000100000200000800001000002800004800003,
    0x80000180000300000800001000001800003000004,0x80000180000300000800001000001c00003800002,0xc0000180000280000800001000001c00003000002,
    0x80000180000300000800001000001c00003800002,0xc0000180000280000800001000001c00003000002,0x10000060000140000400000800000e00001c00003000003,
    0x10000060000180000400000900000c00001c00003000002,0x10000060000180000480000a00000e00001000002800003,0x100000600001c0000400000a00000c00001000002800004,
    0x100000a00001c0000400000900000c00001000002800003,0x10000080000200000400000900000c00001000002800003,0x100000a00001c0000400000900000e00001000002800002,
    0x100000a0000200000400000900000c00001000002800002,0x100000c0000200000400000800000c00001000002800002,0x100000e00001c0000380000900000e00001000002000002,
    0x100000e0000200000380000900000c00001000002000002,0x10000100000200000380000800000c00001000002000002,0x80000180000400000700000c00002000003000003,
    0xc00001c0000380000700000c00001c00002800003,0xc0000200000380000700000e00001800002800002,0xc00001c0000380000700000c00001c00002800003,
    0x100000200000300000700000c00001800002000003,0x100000240000300000700000e00001400002000002,0xc0000200000380000700000e00001800002800002,
    0x40000100000200000800001000002800004800003,0x80000200000380000a00000c00001800002000003,0xa0000200000400000900000c00001400002800002,
    0x80000200000380000a00000c00001800002800002,0x100000a00001c0000400000900000c00001000002800003,0x100000a00001c0000400000900000e00001000002800002,
    0x100000e00001c0000380000900000e00001000002000002,0x10000060000140000400000800000e00001c00003000003,0x10000060000180000480000a00000e00001000002800003,
    0x10000080000200000400000900000c00001000002800003,0x10000060000180000400000900000c00001c00003000002,0x100000c0000200000400000800000c00001000002800002,
    0x10000100000200000380000800000c00001000002000002,0x100000a0000280000500000700000a00001000002000002,0x20000080000280000500000700000800001000002000003,
    0x200000c0000280000500000600000800001000002000002,0x200000c0000280000480000700000800001000002000002,0x200000e0000280000480000700000800001000002000001,
    0x20000100000280000480000600000800001000002000001,0x100000a0000280000500000700000a00001000002000002,0x200000c0000280000480000700000800001000002000002,
    0x20000100000280000480000600000800001000002000001,0x40000100000200000800001000002800004800003,0x80000180000300000800001000001800003000004,
    0x80000180000300000800001000001c00003800002,0xc0000180000280000800001000001c00003000002,0x80000180000300000800001000001c00003800002,
    0xc0000180000280000800001000001c00003000002,0x10000060000140000400000800000e00001c00003000003,0x10000060000180000400000900000c00001c00003000002,
    0x10000060000180000480000a00000e00001000002800003,0x100000600001c0000400000a00000c00001000002800004,0x100000a00001c0000400000900000c00001000002800003,
    0x100000a00001c0000400000900000e00001000002800002,0x100000e00001c0000380000900000e00001000002000002,0x100000e0000200000380000900000c00001000002000002,
    0x10000080000200000400000900000c00001000002800003,0x100000a0000200000400000900000c00001000002800002,0x100000c0000200000400000800000c00001000002800002,
    0x10000100000200000380000800000c00001000002000002,0x80000180000400000700000c00002000003000003,0xc00001c0000380000700000c00001c00002800003,
    0xc0000200000380000700000e00001800002800002,0xc00001c0000380000700000c00001c00002800003,0x100000200000300000700000c00001800002000003,
    0x100000240000300000700000e00001400002000002,0xc0000200000380000700000e00001800002800002,0x40000100000200000800001000002800004800003,
    0x80000200000380000a00000c00001800002000003,0xa0000200000400000900000c00001400002800002,0x80000200000380000a00000c00001800002800002,
    0x100000a00001c0000400000900000c00001000002800003,0x100000a00001c0000400000900000e00001000002800002,0x100000e00001c0000380000900000e00001000002000002,
    0x10000060000140000400000800000e00001c00003000003,0x10000060000180000400000900000c00001c00003000002,0x10000060000180000480000a00000e00001000002800003,
    0x10000080000200000400000900000c00001000002800003,0x100000c0000200000400000800000c00001000002800002,0x10000100000200000380000800000c00001000002000002,
    0x100000a0000280000500000700000a00001000002000002,0x20000080000280000500000700000800001000002000003,0x200000c0000280000500000600000800001000002000002,
    0x200000c0000280000480000700000800001000002000002,0x200000e0000280000480000700000800001000002000001,0x20000100000280000480000600000800001000002000001,
    0x100000a0000280000500000700000a00001000002000002,0x200000c0000280000480000700000800001000002000002,0x20000100000280000480000600000800001000002000001,
    0x20000080000100000200000600001400002800003000002,0x300000a0000100000300000900001000001c00002800001,0x300000a0000140000380000700001000001c00002800001,
    0x300000a0000100000300000900001000001c00002800001,0x300000a0000140000380000700001000001c00002800001,0x20000080000100000200000600001400002800003000002,
    0x300000a0000100000300000900001000001c00002800001,0x300000a0000140000380000700001000001c00002800001,0x300000a0000100000300000900001000001c00002800001,
    0x300000a0000140000380000700001000001c00002800001,0x20000080000100000300000900001400002000002000001,0x20000080000100000280000800001400002800002000001,
    0x30000080000100000300000900001600002000001000001,0x20000080000100000300000900001400002000002000001,0x20000080000100000280000800001400002800002000001,
    0x30000080000100000300000900001600002000001000001,0x300000a0000140000480000a00000e00001400001800001,0x300001000001c0000380000800000c00001400001800001,
    0x400001000001c0000400000700000c00001000001800001,0x300000a0000140000480000a00000e00001400001800001,0x300001000001c0000380000800000c00001400001800001,
    0x400001000001c0000400000700000c00001000001800001,0x40000100000180000300000900000c00001800001000001,0x50000100000180000380000800000c00001400001000001,
    0x50000100000180000380000800000c00001400001000001,0x300000a0000140000380000a00001000001800001800001,0x400000a0000140000480000b00000e00001000001000001,
    0x300000a0000140000380000a00001000001800001800001,0x400000a0000140000480000b00000e00001000001000001,0x400000a00001c0000300000700001200001400002000001,
    0x400000c00001c0000300000800001000001400001800001,0x400000a00001c0000300000700001200001400002000001,0x600000c0000180000300000700001000001000002000001,
    0x400000c00001c0000300000800001000001400001800001,0x60000100000180000300000900000c00001000001000001,0x70000100000180000380000800000c00000c00001000001,
    0x70000100000180000380000800000c00000c00001000001,0x20000080000100000200000600001400002800003000002,0x300000a0000100000300000900001000001c00002800001,
    0x300000a0000140000380000700001000001c00002800001,0x300000a0000100000300000900001000001c00002800001,0x300000a0000140000380000700001000001c00002800001,
    0x20000080000100000280000800001400002800002000001,0x20000080000100000300000900001400002000002000001,0x30000080000100000300000900001600002000001000001,
    0x20000080000100000300000900001400002000002000001,0x20000080000100000280000800001400002800002000001,0x30000080000100000300000900001600002000001000001,
    0x300000a0000140000380000a00001000001800001800001,0x300000a0000140000480000a00000e00001400001800001,0x400000a0000140000480000b00000e00001000001000001,
    0x300001000001c0000380000800000c00001400001800001,0x400001000001c0000400000700000c00001000001800001,0x40000100000180000300000900000c00001800001000001,
    0x50000100000180000380000800000c00001400001000001,0x60000100000180000380000800000c00001000001000001,0x300000a0000140000480000a00000e00001400001800001,
    0x300001000001c0000380000800000c00001400001800001,0x400001000001c0000400000700000c00001000001800001,0x50000100000180000380000800000c00001400001000001,
    0x400000a00001c0000300000700001200001400002000001,0x400000c00001c0000300000800001000001400001800001,0x400000a00001c0000300000700001200001400002000001,
    0x600000c0000180000300000700001000001000002000001,0x300000a0000140000380000a00001000001800001800001,0x400000c00001c0000300000800001000001400001800001,
    0x60000100000180000300000900000c00001000001000001,0x400000a0000140000480000b00000e00001000001000001,0x70000100000180000380000800000c00000c00001000001,
    0x20000080000100000280000800001400002800002000001,0x20000080000100000300000900001400002000002000001,0x30000080000100000300000900001600002000001000001,
    0x20000080000100000300000900001400002000002000001,0x20000080000100000280000800001400002800002000001,0x30000080000100000300000900001600002000001000001,
    0x300000a0000140000380000a00001000001800001800001,0x300000a0000140000480000a00000e00001400001800001,0x400000a0000140000480000b00000e00001000001000001,
    0x300001000001c0000380000800000c00001400001800001,0x400001000001c0000400000700000c00001000001800001,0x40000100000180000300000900000c00001800001000001,
    0x50000100000180000380000800000c00001400001000001,0x60000100000180000380000800000c00001000001000001,0x300000a0000140000480000a00000e00001400001800001,
    0x300001000001c0000380000800000c00001400001800001,0x400001000001c0000400000700000c00001000001800001,0x50000100000180000380000800000c00001400001000001,
    0x400000a00001c0000300000700001200001400002000001,0x400000c00001c0000300000800001000001400001800001,0x400000a00001c0000300000700001200001400002000001,
    0x600000c0000180000300000700001000001000002000001,0x300000a0000140000380000a00001000001800001800001,0x400000c00001c0000300000800001000001400001800001,
    0x60000100000180000300000900000c00001000001000001,0x400000a0000140000480000b00000e00001000001000001,0x70000100000180000380000800000c00000c00001000001]
private theorem checkMasses:∀ i:Fin 512,
    masses[i.val]?.getD 48 =
      ∑ s:Fin 48,(2 ^ 23:ℕ) ^ (((offsets[i.val]?.getD 0) >>> (4*s.val)) % 16):=by
  set_option maxRecDepth 100000 in
  set_option maxHeartbeats 0 in
  decide +kernel
def rowMass (code:ℕ):ℕ:=
  (2 ^ 23:ℕ) ^ (code >>> 9)*(masses[code % 512]?.getD 48)
theorem rowMass_eq (code:ℕ) :
    rowMass code=∑ s:Fin 48,(2 ^ 23:ℕ) ^ distFromCode code s:=by
  let i:Fin 512:=⟨code % 512,Nat.mod_lt _ (by decide)⟩
  have h:=checkMasses i
  change masses[code % 512]?.getD 48=_ at h
  simp only [rowMass,h,Finset.mul_sum,distFromCode,pow_add]
  rfl
end OpenMath.A299896.BarHistogramWeights
namespace OpenMath.A299896.BarHistogram
set_option maxRecDepth 100000 in
def ledgerRows:Array (List ℕ):=#[
  [9934,17102,1466062,1458894,1466062,1604302,145102,152270,290510,283342,290510,428750],
  [5145,1454105,12290,1461250,1461250,1599490,8707,1457666,1457666,1595906,12313,1461273,19458,1468418,1468418,1606658,1457667,1595906,1595906,1734146,1461273,1599513,1468418,1606658,1606658,1744898],
  [9241,144409,1458201,282649,16409,151577,1465369,289817,1465369,289817,1603609,428057],
  [11990,16077,151245,19158,23245,158413,1468118,1472205,296653,2122454,2126541,688845,2129622,2133709,696013,1874646,1878733,572109],
  [2767,10280,1459240,137934,145102,283342,15429,22597,1471557,150596,157764,296004,2125893,2133061,1878085,688196,695364,571460],
  [9274,144441,1458234,282681,22586,157753,1471546,295993,2133050,695353,1878074,571449],
  [8830,1457790,143997,282237,22142,1471102,157309,295549,2132606,1877630,694909,571005],
  [9245,1458205,144413,282653,22557,1471517,157725,295965,2133021,1878045,695325,571421],
  [2080,137248,9241,144409,1458201,282649,15389,150557,22551,157719,1471511,295959,2125853,688157,2133015,695319,1878039,571415],
  [5276,9247,144415,12318,16412,151580,1461278,1465372,289820,1454236,1458207,282655,1461278,1465372,289820,1599518,1603612,428060],
  [6227,9844,145009,1455187,1458804,283249,13318,17006,152174,1462278,1465966,290414,1462278,1465966,290414,1600518,1604206,428654],
  [13319,1462279,1462279,1600519,9733,1458692,1458693,1596932,20484,1469444,1469444,1607684,1458693,1596932,1596933,1735172,1469444,1607684,1607684,1745924],
  [10312,145480,23624,158792,2134088,696392,1459272,283720,1472584,297032,1879112,572488],
  [13383,1462343,17479,1466439,152647,290887,1462343,1600583,1466439,1604679,290887,429127],
  [12364,19163,1468123,16458,23257,1472217,151626,158425,296665,2122828,2129627,1874651,2126922,2133721,1878745,689226,696025,572121],
  [16456,2126920,151624,689224,23255,2133719,158423,696023,1472215,1878743,296663,572119],
  [3147,138315,9946,145114,1458906,283354,9946,145114,17114,152282,1466074,290522,1458906,283354,1466074,290522,1604314,428762],
  [2722,16031,2126495,9887,23199,2133663,1458847,1472159,1878687,137889,151198,688798,145054,158366,695966,283294,296606,572062],
  [22803,157971,2133267,695571,1471763,296211,1878291,571667],
  [8731,1457691,1457691,1595931,12434,1461394,19482,1468442,1468442,1606682,1457690,1595930,1595930,1734170,1461394,1599634,1468442,1606682,1606682,1744922],
  [18463,22559,157727,1467423,1471519,295967,2128927,2133023,695327,1873951,1878047,571423],
  [2825,9369,1458329,10379,16529,1465489,1459339,1465489,1603729,137992,144531,282771,145152,151697,289937,283392,289937,428177],
  [8790,1457750,22102,1471062,2132566,1877590,143958,282198,157270,295510,694870,570966],
  [10922,14935,150103,18062,22094,157262,1467022,1471054,295502,2121386,2125399,687703,2128526,2132558,694862,1873550,1877582,570958],
  [18712,1467672,2129176,1874200,22797,1471757,2133261,1878285,157965,296205,695565,571661],
  [2319,8878,1457838,15032,22190,1471150,2125496,2132654,1877678,137486,144045,282285,150199,157357,295597,687799,694957,571053],
  [5131,12299,1461259,1454091,1461259,1599499,9227,16395,1465355,1458187,1465355,1603595,144395,151563,289803,282635,289803,428043],
  [9895,144654,22200,157367,2132664,694967,1458855,282894,1471160,295607,1877688,571063],
  [5401,1454361,9486,1458446,144654,282894,12560,1461520,16654,1465614,151822,290062,1461520,1599760,1465614,1603854,290062,428302],
  [9840,145007,1458800,283247,23152,158319,1472112,296559,2133616,695919,1878640,572015],
  [8282,1457242,1457242,1595482,11948,19033,1467993,1460908,1467993,1606233,1457241,1595481,1595481,1733721,1460908,1467993,1606233,1599148,1606233,1744473],
  [9892,16043,1465003,144642,151211,289451,1458852,1465003,1603243,282882,289451,427691],
  [11544,15629,150797,2122008,2126093,688397,18692,22786,157954,2129156,2133250,695554,1467652,1471746,296194,1874180,1878274,571650],
  [10405,145160,1459365,283400,22708,157873,1471668,296113,2133172,695473,1878196,571569],
  [15540,22681,1471641,150705,157843,296083,2126004,2133145,1878169,688305,695443,571539],
  [11988,2122452,16074,2126538,151242,688842,19142,2129606,23236,2133700,158404,696004,1468102,1874630,1472196,1878724,296644,572100],
  [5873,9965,145133,1454833,1458925,283373,19180,23275,158443,1468140,1472235,296683,2129644,2133739,696043,1874668,1878763,572139],
  [11892,15985,151153,18683,22776,157944,1467643,1471736,296184,2122356,2126449,688753,2129147,2133240,695544,1874171,1878264,571640],
  [19060,1468020,23153,1472113,158321,296561,2129524,1874548,2133617,1878641,695921,572017],
  [7744,800320,11328,17472,810048,21056,813632,2121792,2127936,1216576,2131520,1220160,11334,17472,810048,21056,813632,24640,30784,823360,2131520,1220160,2135104,2141248,1229888,2118208,1206848,2121792,2127936,1216576,2131520,1220160,2266176,2272320,1360960,2275904,1364544,2121798,2127936,1216576,2131520,1220160,2135104,2141248,1229888,2275904,1364544,2279488,2285632,1374272],
  [6694,18499,2128963,1455654,1467459,1873987,14912,2125376,1463872,1870400,18496,2128960,1467456,1873984,14912,2125376,1463872,1870400,18502,31808,2142272,1467462,1480768,1887296,2125376,2269760,1870400,2014784,2128960,2273344,1873984,2018368,2125376,2269760,1870400,2014784,2128966,2142272,2286656,1873990,1887296,2031680],
  [10887,2121351,7300,20612,2131076,17028,2127492,799876,813188,1219716,809604,1216132,10890,24196,2134660,20612,2131076,17028,30340,2140804,813188,1219716,809604,822916,1229444,2121348,2265732,2117764,2131076,2275460,2127492,2271876,1206404,1219716,1364100,1216132,1360516,2121354,2134660,2279044,2131076,2275460,2127492,2140804,2285188,1219716,1364100,1216132,1229444,1373828],
  [6263,1455223,18566,1467526,2129030,1874054,14979,1463939,2125443,1870467,18055,1467015,2128519,1873543,14468,1463428,2124932,1869956,18058,1467018,31364,1480324,2141828,1886852,2124932,1869956,2269316,2014340,2128516,1873540,2272900,2017924,2124932,1869956,2269316,2014340,2128522,1873546,2141828,1886852,2286212,2031236],
  [10873,17017,809593,20601,813177,2121337,2127481,1216121,2131065,1219705,20601,813177,24185,30329,822905,2131065,1219705,2134649,2140793,1229433,2121337,2127481,1216121,2131065,1219705,2265721,2271865,1360505,2275449,1364089,2131065,1219705,2134649,2140793,1229433,2275449,1364089,2279033,2285177,1373817],
  [4737,18043,2128507,1453697,1467003,1873531,14458,2124922,1463418,1869946,18041,2128505,1467001,1873529,14457,2124921,1463417,1869945,18048,31353,2141817,1467008,1480313,1886841,2124921,2269305,1869945,2014329,2128505,2272889,1873529,2017913,2124921,2269305,1869945,2014329,2128512,2141817,2286201,1873536,1886841,2031225],
  [2292,137459,9848,144627,1458808,282867,14985,150152,22153,157320,1471113,295560,2125449,687752,2132617,694920,1877641,571016],
  [7744,2118208,4160,17472,2127936,800320,1206848,796736,810048,1216576,7731,21038,2131502,17454,2127918,800302,813614,1220142,810030,1216558,21038,2131502,17454,30766,2141230,813614,1220142,810030,823342,1229870,2118195,2131502,2275886,2127918,2272302,1206830,1220142,1364526,1216558,1360942,2131502,2275886,2127918,2141230,2285614,1220142,1364526,1216558,1229870,1374254],
  [11331,18484,1467444,2121795,2128948,1873972,14894,1463854,2125358,1870382,11310,18478,1467438,2121774,2128942,1873966,14899,1463859,2125358,1870382,24622,31790,1480750,2135086,2142254,1887278,2125358,1870382,2269742,2014766,2121774,2128942,1873966,2266158,2273326,2018350,2125363,1870387,2269742,2014766,2135086,2142254,1887278,2279470,2286638,2031662],
  [11319,17463,810039,21047,813623,2121783,2127927,1216567,2131511,1220151,21047,813623,24631,30775,823351,2131511,1220151,2135095,2141239,1229879,2121783,2127927,1216567,2131511,1220151,2266167,2272311,1360951,2275895,1364535,2131511,1220151,2135095,2141239,1229879,2275895,1364535,2279479,2285623,1374263],
  [5183,18493,2128957,1454143,1467453,1873981,14903,2125367,1463863,1870391,18487,2128951,1467447,1873975,14907,2125367,1463867,1870391,18494,31799,2142263,1467454,1480759,1887287,2125367,2269751,1870391,2014775,2128951,2273335,1873975,2018359,2125371,2269751,1870395,2014775,2128958,2142263,2286647,1873982,1887287,2031671],
  [7739,21033,2131497,17449,2127913,800311,813609,1220137,810025,1216553,21033,2131497,17463,30761,2141225,813609,1220137,810039,823337,1229865,2118203,2131497,2275881,2127913,2272297,1206839,1220137,1364521,1216553,1360937,2131497,2275881,2127927,2141225,2285609,1220137,1364521,1216567,1229865,1374249],
  [14890,1463850,2125354,1870378,11305,18473,1467433,2121769,2128937,1873961,14892,1463852,2125353,1870377,11326,18477,1467437,24617,31785,1480745,2135081,2142249,1887273,2125353,1870377,2269737,2014761,2121769,2128937,1873961,2266153,2273321,2018345,2125356,1870380,2269737,2014761,2121790,2128941,1873965,2135081,2142249,1887273,2279465,2286633,2031657],
  [5154,797729,8405,800960,18112,810688,2118869,1207488,2128576,1217216,8738,801313,18112,810688,21696,814272,2128576,1217216,2132160,1220800,18466,811041,21696,814272,31424,824000,2132160,1220800,2141888,1230528,2119202,1207841,2128576,1217216,2132160,1220800,2272960,1361600,2276544,1365184,2128930,1217569,2132160,1220800,2141888,1230528,2276544,1365184,2286272,1374912],
  [15573,2126037,1464533,1871061,11969,2122432,19137,2129600,1468097,1874624,15553,2126016,1464513,1871040,25280,2135744,32448,2142912,1481408,1887936,2126016,2270400,1871040,2015424,2122433,2266816,2129601,2273984,1874625,2019008,2126017,2270400,1871041,2015424,2135744,2280128,2142912,2287296,1887936,2032320],
  [19491,1468451,2129955,1874979,15907,1464867,2126371,1871395,19490,1468450,2129953,1874977,15906,1464866,2126369,1871393,32801,1481761,2143265,1888289,2126369,1871393,2270753,2015777,2129954,1874978,2274337,2019361,2126370,1871394,2270753,2015777,2143265,1888289,2287649,2032673],
  [12323,2122787,8739,2119203,18465,2128929,801313,1207841,811041,1217569,12322,2122785,22049,2132513,18465,2128929,814625,1221153,811041,1217569,25633,2136097,22049,2132513,31777,2142241,814625,1221153,824353,1230881,2122786,2267169,2132513,2276897,2128929,2273313,1221153,1365537,1217569,1361953,2136097,2280481,2132513,2276897,2142241,2286625,1221153,1365537,1230881,1375265],
  [6220,10314,145482,1455180,1459274,283722,19532,23626,158794,1468492,1472586,297034,2129996,2134090,696394,1875020,1879114,572490],
  [5854,1454814,13010,1461970,1461970,1600210,9424,1458384,1458384,1596624,13020,1461980,20176,1469136,1469136,1607376,1458384,1596624,1596624,1734864,1461980,1600220,1469136,1607376,1607376,1745616],
  [9891,17053,1466013,1458851,1466013,1604253,145056,152221,290461,283296,290461,428701],
  [16032,23200,1472160,2126496,2133664,1878688,151200,158368,296608,688800,695968,572064],
  [6678,12348,1461308,10277,16440,1465400,145095,151608,289848,1455638,1461308,1599548,1459237,1465400,1603640,283335,289848,428088],
  [19145,23239,158407,2129609,2133703,696007,1468105,1472199,296647,1874633,1878727,572103],
  [11295,18456,1467416,15391,22552,1471512,150559,157720,295960,2121759,2128920,1873944,2125855,2133016,1878040,688159,695320,571416],
  [15125,2125589,1464085,1870613,11491,24802,2135266,1460451,1473762,1880290,807650,1214178,945890,1090274,804066,817378,1223906,942306,955618,1100002],
  [18710,1467670,2129174,1874198,15075,1464035,2125539,1870563,24803,1473763,2135267,1880291,807650,945890,1214178,1090274,817378,955618,1223906,1100002],
  [14934,2125398,22093,2132557,1471053,1877581,150102,687702,157261,694861,295501,570957],
  [1624,8783,1457743,8783,15951,1464911,1457743,1464911,1603151,136792,143951,282191,143951,151119,289359,282191,289359,427599],
  [11867,1460827,15957,1464917,151125,289365,1460827,1599067,1464917,1603157,289365,427605],
  [4784,8791,143959,18090,22103,157271,2128554,2132567,694871,1453744,1457751,282199,1467050,1471063,295511,1873578,1877591,570967],
  [5635,18475,2128939,1454595,1467435,1873963,9227,22537,2133001,1458187,1471497,1878025,144395,157705,695305,282635,295945,571401],
  [1,5174,1454134,11317,18485,1467445,2121781,2128949,1873973,2066,9232,1458192,15376,22544,1471504,2125840,2133008,1878032,137234,144400,282640,150544,157712,295952,688144,695312,571408],
  [5229,1454189,12303,1461263,1461263,1599503,9233,1458193,16398,1465358,1465358,1603598,144401,282641,151566,289806,289806,428046],
  [10358,22661,2133125,1459318,1471621,1878149,145133,157826,695426,283373,296066,571522],
  [15493,22631,1471591,2125957,2133095,1878119,150658,157796,296036,688258,695396,571492],
  [6228,9845,144615,11903,15996,151164,1460863,1464956,289404,1455188,1458805,282855,1460863,1464956,289404,1599103,1603196,427644],
  [5853,1454813,13009,1461969,1461969,1600209,9931,1458891,17099,1466059,1466059,1604299,145099,283339,152267,290507,290507,428747],
  [10279,1459239,22594,1471554,2133058,1878082,145099,283339,157761,296001,695361,571457],
  [19156,2129620,1468116,1874644,23242,2133706,1472202,1878730,158410,696010,296650,572106],
  [2764,15426,2125890,9265,22577,2133041,1458225,1471537,1878065,137931,150593,688193,144432,157744,695344,282672,295984,571440],
  [9495,22802,2133266,144660,157969,695569,1458455,1471762,1878290,282900,296209,571665],
  [9492,144660,1458452,282900,16660,151828,1465620,290068,1465620,290068,1603860,428308],
  [8972,1457930,1457931,1596170,12567,1461527,19722,1468682,1468682,1606922,1457932,1596170,1596171,1734410,1461527,1599767,1468682,1606922,1606922,1745162],
  [13064,1462024,17160,1466120,152328,290568,1462024,1600264,1466120,1604360,290568,428808],
  [7337,2117801,14477,2124941,1463437,1869965,17064,2127528,24204,2134668,1473164,1879692,799912,1206440,807052,1213580,945292,1089676,809640,1216168,816780,1223308,955020,1099404],
  [7320,14480,1463440,2117783,2124944,1869968,3766,10895,1459855,17046,24207,1473167,2127510,2134671,1879695,799893,807052,945292,1206421,1213580,1089676,796339,803468,941708,809621,816780,955020,1216149,1223308,1099404],
  [10937,2121401,18095,2128559,1467055,1873583,7347,2117811,14504,2124968,1463464,1869992,17075,2127539,24232,2134696,1473192,1879720,799923,1206451,807080,1213608,945320,1089704,809651,1216179,816808,1223336,955048,1099432],
  [14505,1463465,2124969,1869993,10920,1459880,24232,1473192,2134696,1879720,807080,945320,1213608,1089704,803496,941736,816808,955048,1223336,1099432],
  [10934,2121395,20659,2131123,17075,2127539,813235,1219763,809651,1216179,24243,2134707,20659,2131123,30387,2140851,813235,1219763,822963,1229491,2121398,2265779,2131123,2275507,2127539,2271923,1219763,1364147,1216179,1360563,2134707,2279091,2131123,2275507,2140851,2285235,1219763,1364147,1229491,1373875],
  [6310,1455270,18105,1467065,2128569,1873593,14515,1463475,2124979,1870003,18102,1467062,2128563,1873587,15026,1463986,2124979,1870003,18613,1467573,31411,1480371,2141875,1886899,2124979,1870003,2269363,2014387,2128566,1873590,2272947,2017971,2125490,1870514,2269363,2014387,2129077,1874101,2141875,1886899,2286259,2031283],
  [7858,799923,17045,809621,20629,813205,2127509,1216149,2131093,1219733,17078,809651,20629,813205,30357,822933,2131093,1219733,2140821,1229461,2118322,1206451,2127509,1216149,2131093,1219733,2271893,1360533,2275477,1364117,2127542,1216179,2131093,1219733,2140821,1229461,2275477,1364117,2285205,1373845],
  [14488,2124951,1463448,1869975,10907,2121366,18075,2128534,1467035,1873558,14996,2124949,1463956,1869973,11445,24213,2134677,18586,31381,2141845,1467546,1480341,1886869,2124949,2269333,1869973,2014357,2121371,2265749,2128539,2272917,1873563,2017941,2125460,2269333,1870484,2014357,2121909,2134677,2279061,2129050,2141845,2286229,1874074,1886869,2031253],
  [13037,17133,152301,1461997,1466093,290541,1461997,1466093,290541,1600237,1604333,428781],
  [2675,137842,15984,151151,2126448,688751,9468,144633,22775,157942,2133239,695542,1458428,282873,1471735,296182,1878263,571638],
  [10276,145092,16431,151599,1465391,289839,1459236,283332,1465391,289839,1603631,428079],
  [8717,1457677,1457677,1595917,6664,12338,1461298,12387,19468,1468428,1461347,1468428,1606668,1457676,1595916,1595916,1734156,1455624,1461298,1599538,1461347,1468428,1606668,1599587,1606668,1744908],
  [2798,9319,1458279,137965,144484,282724,10332,16482,1465442,145125,151650,289890,1459292,1465442,1603682,283365,289890,428130],
  [7290,2117754,17017,2127481,799865,1206393,809593,1216121,20573,2131037,16989,2127453,813149,1219677,809565,1216093,20573,2131037,30301,2140765,813149,1219677,822877,1229405,2131037,2275421,2127453,2271837,1219677,1364061,1216093,1360477,2131037,2275421,2140765,2285149,1219677,1364061,1229405,1373789],
  [10875,18017,1466977,2121339,2128481,1873505,14432,1463392,2124896,1869920,10846,18014,1466974,2121309,2128477,1873501,14431,1463391,2124893,1869917,24157,31325,1480285,2134621,2141789,1886813,2124893,1869917,2269277,2014301,2121310,2128478,1873502,2265693,2272861,2017885,2124895,1869919,2269277,2014301,2134621,2141789,1886813,2279005,2286173,2031197],
  [18442,22538,157706,1467402,1471498,295946,2128906,2133002,695306,1873930,1878026,571402],
  [11398,2121862,18537,2129001,1467497,1874025,14949,2125413,1463909,1870437,10858,2121322,18026,2128490,1466986,1873514,14444,2124902,1463404,1869926,24166,2134630,31334,2141798,1480294,1886822,2124902,2269286,1869926,2014310,2121320,2265702,2128488,2272870,1873512,2017894,2124907,2269286,1869931,2014310,2134630,2279014,2141798,2286182,1886822,2031206],
  [3719,796292,7811,799876,17031,809604,2118275,1206404,2127495,1216132,7276,799846,16998,809574,20582,813158,2127462,1216102,2131046,1219686,17000,809574,20582,813158,30310,822886,2131046,1219686,2140774,1229414,2117739,1206374,2127462,1216102,2131046,1219686,2271846,1360486,2275430,1364070,2127464,1216102,2131046,1219686,2140774,1229414,2275430,1364070,2285158,1373798],
  [11281,18449,1467409,15377,22545,1471505,150545,157713,295953,2121745,2128913,1873937,2125841,2133009,1878033,688145,695313,571409],
  [11970,18114,810690,21698,814274,2122434,2128578,1217218,2132162,1220802,21698,814274,25282,31426,824002,2132162,1220802,2135746,2141890,1230530,2122434,2128578,1217218,2132162,1220802,2266818,2272962,1361602,2276546,1365186,2132162,1220802,2135746,2141890,1230530,2276546,1365186,2280130,2286274,1374914],
  [19139,2129603,1468099,1874627,15555,2126019,1464515,1871043,19138,2129602,1468098,1874626,15621,2126018,1464581,1871042,32450,2142914,1481410,1887938,2126018,2270402,1871042,2015426,2129602,2273986,1874626,2019010,2126085,2270402,1871109,2015426,2142914,2287298,1887938,2032322],
  [5900,1454860,9992,1458952,145160,283400,19207,1468167,23302,1472262,158470,296710,2129671,1874695,2133766,1878790,696070,572166],
  [8453,21695,2132159,18111,2128575,800962,814271,1220799,810687,1217215,21695,2132159,18114,31423,2141887,814271,1220799,810690,823999,1230527,2118917,2132159,2276543,2128575,2272959,1207490,1220799,1365183,1217215,1361599,2132159,2276543,2128578,2141887,2286271,1220799,1365183,1217218,1230527,1374911],
  [15560,1464520,2126024,1871048,11967,19135,1468095,2122431,2129599,1874623,15615,1464575,2126015,1871039,25279,32447,1481407,2135743,2142911,1887935,2126015,1871039,2270399,2015423,2122431,2129599,1874623,2266815,2273983,2019007,2126079,1871103,2270399,2015423,2135743,2142911,1887935,2280127,2287295,2032319],
  [12039,16134,151302,19201,23296,158464,1468161,1472256,296704,2122503,2126598,688902,2129665,2133760,696064,1874689,1878784,572160],
  [12012,19174,1468134,16107,23269,1472229,151275,158437,296677,2122476,2129638,1874662,2126571,2133733,1878757,688875,696037,572133],
  [9465,144633,16633,151801,1465593,290041,1458425,282873,1465593,290041,1603833,428281],
  [8945,1457905,1457904,1596144,5374,12540,1461500,12533,19695,1468655,1461493,1468655,1606895,1457903,1596143,1596143,1734383,1454334,1461500,1599740,1461493,1468655,1606895,1599733,1606895,1745135],
  [9459,16627,1465587,144627,151795,290035,1458419,1465587,1603827,282867,290035,428275],
  [6217,1455177,19529,1468489,2129993,1875017,15892,1464852,2126356,1871380,12308,1461268,25620,1474580,2136084,1881108,808467,946707,1214995,1091091,804883,943123,818195,956435,1224723,1100819],
  [19477,2129941,1468437,1874965,15893,2126357,1464853,1871381,25619,2136083,1474579,1881107,808467,1214995,946707,1091091,818195,1224723,956435,1100819],
  [12309,19134,1468094,2122773,2129598,1874622,8725,15550,1464510,2119189,2126014,1871038,18451,25277,1474237,2128915,2135741,1880765,801299,808125,946365,1207827,1214653,1090749,811027,817853,956093,1217555,1224381,1100477],
  [15594,2126058,1464554,1871082,11965,25277,2135741,1460925,1474237,1880765,808125,1214653,946365,1090749,804541,817853,1224381,942781,956093,1100477],
  [15571,1464531,2126035,1871059,11964,1460924,25275,1474235,2135739,1880763,808123,946363,1214651,1090747,804539,942779,817851,956091,1224379,1100475],
  [12361,2122825,19160,2129624,1468120,1874648,8724,2119188,15548,2126012,1464508,1871036,18452,2128916,25276,2135740,1474236,1880764,801299,1207827,808123,1214651,946363,1090747,811027,1217555,817851,1224379,956091,1100475],
  [8426,15588,1464548,2118890,2126052,1871076,18109,25274,1474234,2128573,2135738,1880762,800957,808122,946362,1207485,1214650,1090746,810685,817850,956090,1217213,1224378,1100474],
  [8403,2118867,15557,2126021,1464517,1871045,5140,18107,2128571,11962,25274,2135738,1460922,1474234,1880762,800955,1207483,808122,1214650,946362,1090746,797715,810683,1217211,804538,817850,1224378,942778,956090,1100474],
  [11517,18685,1467645,15602,22770,1471730,150770,157938,296178,2121981,2129149,1874173,2126066,2133234,1878258,688370,695538,571634],
  [7957,2118421,17634,2128098,800482,1207010,810210,1216738,21215,2131679,17631,2128095,813791,1220319,810207,1216735,21215,2131679,30943,2141407,813791,1220319,823519,1230047,2131679,2276063,2128095,2272479,1220319,1364703,1216735,1361119,2131679,2276063,2141407,2285791,1220319,1364703,1230047,1374431],
  [15107,1464067,2125571,1870595,11487,18655,1467615,2121951,2129119,1874143,15080,1464040,2125535,1870559,24799,31967,1480927,2135263,2142431,1887455,2125535,1870559,2269919,2014943,2121951,2129119,1874143,2266335,2273503,2018527,2125544,1870568,2269919,2014943,2135263,2142431,1887455,2279647,2286815,2031839],
  [18665,22759,157927,1467625,1471719,296167,2129129,2133223,695527,1874153,1878247,571623],
  [15098,1464058,2125562,1870586,11489,18657,1467617,2121952,2129120,1874144,15073,1464033,2125536,1870560,24800,31968,1480928,2135264,2142432,1887456,2125536,1870560,2269920,2014944,2121953,2129121,1874145,2266336,2273504,2018528,2125537,1870561,2269920,2014944,2135264,2142432,1887456,2279648,2286816,2031840],
  [7930,2118394,4691,17632,2128096,800480,1207008,797264,810208,1216736,8275,21216,2131680,17632,2128096,800848,813792,1220320,810208,1216736,21216,2131680,18001,30944,2141408,813792,1220320,810576,823520,1230048,2118737,2131680,2276064,2128096,2272480,1207376,1220320,1364704,1216736,1361120,2131680,2276064,2128465,2141408,2285792,1220320,1364704,1217104,1230048,1374432],
  [19107,2129571,1468067,1874595,15443,2125906,1464403,1870930,19027,2129490,1467987,1874514,15443,2125904,1464403,1870928,32336,2142800,1481296,1887824,2125904,2270288,1870928,2015312,2129489,2273872,1874513,2018896,2125905,2270288,1870929,2015312,2142800,2287184,1887824,2032208],
  [8275,800848,11939,18002,810576,2118738,1207376,2122403,2128466,1217104,11859,18000,810576,21584,814160,2122322,2128464,1217104,2132048,1220688,21584,814160,25168,31312,823888,2132048,1220688,2135632,2141776,1230416,2122321,2128464,1217104,2132048,1220688,2266704,2272848,1361488,2276432,1365072,2132048,1220688,2135632,2141776,1230416,2276432,1365072,2280016,2286160,1374800]
]
end OpenMath.A299896.BarHistogram
namespace OpenMath.A299896.BarHistogram
open BarHistogramWeights GeneratingFunction
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ledger_mass_eq:∀ j:Fin 18,
    (∑ c:Fin 128,((ledgerRows[c.val]!).map
      (fun x=>if x / 131072=j.val then rowMass (x % 131072) else 0)).sum) =
    ∑ k:Fin 272,((histogramGroups.get j).2.getD k.val 0).toNat*(2 ^ 23:ℕ) ^ k.val:=by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem degrees_bounded:∀ j:Fin 18,(histogramGroups.get j).2.length ≤ 272:=by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem coeff_eq_zero (j:Fin 18) (d:ℕ) (hd:272 ≤ d) :
    (histogramGroups.get j).2.getD d 0=0:=
  List.getD_eq_default _ _ ((degrees_bounded j).trans hd)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem coeff_bounds_finite:∀ (j:Fin 18) (k:Fin 272),
    0 ≤ (histogramGroups.get j).2.getD k.val 0 ∧
    ((histogramGroups.get j).2.getD k.val 0).toNat < 2 ^ 23:=by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem coeff_bounds (j:Fin 18) (d:ℕ) :
    0 ≤ (histogramGroups.get j).2.getD d 0 ∧
    ((histogramGroups.get j).2.getD d 0).toNat < 2 ^ 23:=by
  by_cases hd:d < 272
  · exact coeff_bounds_finite j ⟨d,hd⟩
  · rw [coeff_eq_zero j d (by omega)]
    decide
end OpenMath.A299896.BarHistogram
namespace OpenMath.A299896.BarHistogram
open BarData BarHistogramWeights GeneratingFunction OMA.S_oeis_a299896
set_option maxRecDepth 16384 in
private theorem code_lt (p:Vec):BarTable.anchorCode p < 131072:=
  Nat.mod_lt _ (by decide)
set_option maxRecDepth 16384 in
theorem dist_lt (p:Vec) (s:Fin 48):BarTable.anchorDist p s < 272:=by
  rw [anchorDist_eq,distFromCode,Nat.shiftRight_eq_div_pow]
  have h:=code_lt p
  have ht:=Nat.mod_lt ((BarTable.offsets[BarTable.anchorCode p % 512]?.getD 0) >>> (4*s.val)) (by decide:0<16)
  norm_num at *
  omega
set_option maxRecDepth 16384 in
private theorem tag_spec (u:Valid FastChart.locate) :
    tag u.val / 131072=(labelAt (FastChart.locate (decode u.val)) (decode u.val)).val ∧
    tag u.val % 131072=BarTable.anchorCode (decode u.val):=by
  have hs:=((correct_iff _ _).mp u.property).2.2.2
  rw [tag,kind_valid u,hs]
  have h:=code_lt (decode u.val)
  omega
set_option maxRecDepth 16384 in
def packed (j:Fin 18) (x:ℕ):ℕ:=
  if x / 131072=j.val then rowMass (x % 131072) else 0
set_option maxRecDepth 16384 in
private theorem sum_at_tag (u:Valid FastChart.locate) (j:Fin 18) :
    (∑ s:Fin 48,if labelAt (FastChart.locate (decode u.val)) (decode u.val)=j then
      (2^23:ℕ) ^ BarTable.anchorDist (decode u.val) s else 0)=packed j (tag u.val):=by
  simp only [packed,(tag_spec u).1,(tag_spec u).2,Fin.val_inj,rowMass_eq,anchorDist_eq]
  split <;> simp_all
variable {F:RationalFan (Fin 66) (Fin 128) Vec} (M:ChartModel F)
set_option maxRecDepth 16384 in
private abbrev Address:=Fin 48 × F.AnchorCell
set_option maxRecDepth 16384 in
private def classOf (a:Address (F:=F)):Fin 18:=
  labelAt (FastChart.locate a.2.val) a.2.val
set_option maxRecDepth 16384 in
private def degree (a:Address (F:=F)):Fin 272:=
  ⟨BarTable.anchorDist a.2.val a.1,dist_lt _ _⟩
set_option maxRecDepth 16384 in
private abbrev addrEq:=anchorCodes M FastChart.locate FastChart.locates reconstruct
set_option maxRecDepth 16384 in
private noncomputable abbrev anchorFintype:Fintype F.AnchorCell:=
  Fintype.ofEquiv (Valid FastChart.locate) (addrEq M).symm
include M in
set_option maxRecDepth 16384 in
private theorem size_bound [Fintype F.AnchorCell]:Fintype.card (Address (F:=F)) < 2^23:=by
  have h:Fintype.card (Valid FastChart.locate) ≤ Fintype.card Code:=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  change Fintype.card (Fin 48 × F.AnchorCell) < _
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_congr (addrEq M)]
  norm_num [Code,Digits,Fintype.card_prod] at h ⊢
  omega
include M in
set_option maxRecDepth 16384 in
theorem masses_on_ledger [Fintype F.AnchorCell] (j:Fin 18) :
    (∑ a ∈ Finset.univ.filter (fun a:Address (F:=F)=>classOf a=j),
      (2^23:ℕ)^(degree a).val) =
      ∑ c:Fin 128,((ledger c).map (packed j)).sum:=by
  rw [Finset.sum_filter,Fintype.sum_prod_type,Finset.sum_comm]
  rw [← sum_ledger]
  rw [← (addrEq M).sum_comp (fun u=>packed j (tag u.val))]
  apply Finset.sum_congr rfl
  intro a _
  let u:=addrEq M a
  have hd:decode u.val=a.val:=decode_encode M FastChart.locate FastChart.locates reconstruct a
  change (∑ s:Fin 48,if labelAt (FastChart.locate a.val) a.val=j then
    (2^23:ℕ)^BarTable.anchorDist a.val s else 0)=packed j (tag u.val)
  simpa only [hd] using sum_at_tag u j
include M in
set_option maxRecDepth 16384 in
theorem counts_from_ledger [Fintype F.AnchorCell] (checked:∀ c:Fin 128,ledger c=ledgerRows[c.val]!)
    (j:Fin 18) (d:ℕ):(histogramGroups.get j).2.getD d 0 =
      ↑(Finset.univ.filter (fun a:Address (F:=F)=>
        classOf a=j ∧ BarTable.anchorDist a.2.val a.1=d)).card:=by
  by_cases hd:d < 272
  · let k:Fin 272:=⟨d,hd⟩
    let expected (j:Fin 18) (k:Fin 272):=((histogramGroups.get j).2.getD k.val 0).toNat
    have he (j:Fin 18) :
        (∑ a ∈ Finset.univ.filter (fun a:Address (F:=F)=>classOf a=j),
          (2^23:ℕ)^(degree a).val)=∑ k:Fin 272,expected j k*(2^23:ℕ)^k.val:=by
      rw [masses_on_ledger M]; simp_rw [checked]; exact ledger_mass_eq j
    have hc:=PackedHistogram.binned_counts_of_packed (classOf (F:=F)) degree expected
      (2^23:ℕ) (by decide) (size_bound M) (fun j k=>(coeff_bounds j k.val).2) he j k
    have split (a:Address (F:=F)):degree a=k ↔ BarTable.anchorDist a.2.val a.1=d:=
      Fin.ext_iff
    have hs:(Finset.univ.filter fun a:Address (F:=F)=>classOf a=j ∧ degree a=k) =
        (Finset.univ.filter fun a:Address (F:=F)=>classOf a=j ∧
          BarTable.anchorDist a.2.val a.1=d):=
      Finset.filter_congr fun a _=>and_congr_right fun _=>split a
    rw [hs] at hc
    rw [← Int.toNat_of_nonneg (coeff_bounds j d).1]
    change ((expected j k:ℕ):ℤ)=_
    exact congrArg (fun t:ℕ=>(t:ℤ)) hc.symm
  · rw [coeff_eq_zero j d (by omega)]
    have hempty:(Finset.univ.filter (fun a:Address (F:=F)=>
        classOf a=j ∧ BarTable.anchorDist a.2.val a.1=d))=∅:=by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro a ha
      have e:=(Finset.mem_filter.mp ha).2.2
      have hb:=dist_lt a.2.val a.1
      omega
    simp [hempty]
include M in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
theorem root_of_ledger (checked:∀ c:Fin 128,ledger c=ledgerRows[c.val]!)
    (dist:∀ x:Vertex,bar.edist origin x=↑(BarTable.distance x.2 x.1)) :
    ∀ n:ℕ,(∑ j ∈ Finset.range (n+1),denominator.getD j 0*(coordination (n-j):ℤ)) =
      OMA.S_oeis_a299896.numerator.getD n 0:=by
  let _:=anchorFintype M
  exact recurrence M (fun a=>FastChart.locate a.val) (fun a=>FastChart.locates a.val)
    (fun a=>labelAt (FastChart.locate a.val) a.val) (fun a=>labelAt_weights _ _)
    (counts_from_ledger M checked) dist
end OpenMath.A299896.BarHistogram
namespace OpenMath.A299896.BarHistogram
open BarData
def entry (c:Fin 128) (x y z:Fin 9):List ℕ:=
 let u:Code:=(c,x,y,z)
 if correct FastChart.locate u then [tag u] else []
def maskLedger (mask:ℕ) (c:Fin 128):List ℕ:=
 (List.ofFn fun x:Fin 9=> (List.ofFn fun y:Fin 9=>
 (List.ofFn fun z:Fin 9=> if mask.testBit (16*(x.val%4)+4*(y.val%4)+z.val%4)
 then entry c x y z else []).flatten).flatten).flatten
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ledger_eq_mask (c:Fin 128):ledger c = maskLedger residueMasks[c.val]! c:=by
 simp only [ledger,maskLedger,entry,integralCheck,residue,Bool.and_eq_true,ite_and]
def fromCodes (c:Fin 128) (codes:List ℕ):List ℕ:=
 codes.flatMap fun a=> entry c ⟨(a/81)%9,Nat.mod_lt _ (by decide)⟩
   ⟨(a/9)%9,Nat.mod_lt _ (by decide)⟩ ⟨a%9,Nat.mod_lt _ (by decide)⟩
def codes0:List ℕ:=[0,4,8,36,40,44,72,76,80,324,328,332,360,364,368,396,400,404,648,652,656,684,688,692,720,724,728]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mask0 (c:Fin 128):maskLedger 1 c = fromCodes c codes0:=by
  simp +decide only [maskLedger,fromCodes,codes0,List.ofFn_succ,List.ofFn_zero,List.flatten_cons,List.flatten_nil,List.flatMap_cons,List.flatMap_nil,List.append_assoc,List.append_nil,List.nil_append,ite_true,ite_false]
  rfl
def codes1:List ℕ:=[0,4,8,36,40,44,72,76,80,182,186,218,222,324,328,332,360,364,368,396,400,404,506,510,542,546,648,652,656,684,688,692,720,724,728]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mask1 (c:Fin 128):maskLedger 4398046511105 c = fromCodes c codes1:=by
  simp +decide only [maskLedger,fromCodes,codes1,List.ofFn_succ,List.ofFn_zero,List.flatten_cons,List.flatten_nil,List.flatMap_cons,List.flatMap_nil,List.append_assoc,List.append_nil,List.nil_append,ite_true,ite_false]
  rfl
def codes2:List ℕ:=[0,4,8,20,24,36,40,44,56,60,72,76,80,164,168,180,184,188,200,204,216,220,224,236,240,324,328,332,344,348,360,364,368,380,384,396,400,404,488,492,504,508,512,524,528,540,544,548,560,564,648,652,656,668,672,684,688,692,704,708,720,724,728]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mask2 (c:Fin 128):maskLedger 1116691497985 c = fromCodes c codes2:=by
  simp +decide only [maskLedger,fromCodes,codes2,List.ofFn_succ,List.ofFn_zero,List.flatten_cons,List.flatten_nil,List.flatMap_cons,List.flatMap_nil,List.append_assoc,List.append_nil,List.nil_append,ite_true,ite_false]
  rfl
def codes3:List ℕ:=[0,4,8,36,40,44,72,76,80,102,106,138,142,164,168,200,204,236,240,262,266,298,302,324,328,332,360,364,368,396,400,404,426,430,462,466,488,492,524,528,560,564,586,590,622,626,648,652,656,684,688,692,720,724,728]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mask3 (c:Fin 128):maskLedger 144115205389942785 c = fromCodes c codes3:=by
  simp +decide only [maskLedger,fromCodes,codes3,List.ofFn_succ,List.ofFn_zero,List.flatten_cons,List.flatten_nil,List.flatMap_cons,List.flatMap_nil,List.append_assoc,List.append_nil,List.nil_append,ite_true,ite_false]
  rfl
def codes4:List ℕ:=[0,4,8,36,40,44,72,76,80,110,114,146,150,180,184,188,216,220,224,254,258,290,294,324,328,332,360,364,368,396,400,404,434,438,470,474,504,508,512,540,544,548,578,582,614,618,648,652,656,684,688,692,720,724,728]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mask4 (c:Fin 128):maskLedger 18015499094851585 c = fromCodes c codes4:=by
  simp +decide only [maskLedger,fromCodes,codes4,List.ofFn_succ,List.ofFn_zero,List.flatten_cons,List.flatten_nil,List.flatMap_cons,List.flatMap_nil,List.append_assoc,List.append_nil,List.nil_append,ite_true,ite_false]
  rfl
def codes5:List ℕ:=[0,4,8,36,40,44,72,76,80,164,168,200,204,236,240,324,328,332,360,364,368,396,400,404,488,492,524,528,560,564,648,652,656,684,688,692,720,724,728]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mask5 (c:Fin 128):maskLedger 17179869185 c = fromCodes c codes5:=by
  simp +decide only [maskLedger,fromCodes,codes5,List.ofFn_succ,List.ofFn_zero,List.flatten_cons,List.flatten_nil,List.flatMap_cons,List.flatMap_nil,List.append_assoc,List.append_nil,List.nil_append,ite_true,ite_false]
  rfl
def codes6:List ℕ:=[0,4,8,36,40,44,72,76,80,180,184,188,216,220,224,324,328,332,360,364,368,396,400,404,504,508,512,540,544,548,648,652,656,684,688,692,720,724,728]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mask6 (c:Fin 128):maskLedger 1099511627777 c = fromCodes c codes6:=by
  simp +decide only [maskLedger,fromCodes,codes6,List.ofFn_succ,List.ofFn_zero,List.flatten_cons,List.flatten_nil,List.flatMap_cons,List.flatMap_nil,List.append_assoc,List.append_nil,List.nil_append,ite_true,ite_false]
  rfl
def sparseLedger (c:Fin 128):List ℕ:=
 if residueMasks[c.val]! = 1 then fromCodes c codes0 else
 if residueMasks[c.val]! = 4398046511105 then fromCodes c codes1 else
 if residueMasks[c.val]! = 1116691497985 then fromCodes c codes2 else
 if residueMasks[c.val]! = 144115205389942785 then fromCodes c codes3 else
 if residueMasks[c.val]! = 18015499094851585 then fromCodes c codes4 else
 if residueMasks[c.val]! = 17179869185 then fromCodes c codes5 else
 if residueMasks[c.val]! = 1099511627777 then fromCodes c codes6 else
 ledger c
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sparseLedger_eq (c:Fin 128):sparseLedger c = ledger c:=by
 unfold sparseLedger
 split_ifs with h0 h1 h2 h3 h4 h5 h6
 · rw [← mask0,← h0,← ledger_eq_mask]
 · rw [← mask1,← h1,← ledger_eq_mask]
 · rw [← mask2,← h2,← ledger_eq_mask]
 · rw [← mask3,← h3,← ledger_eq_mask]
 · rw [← mask4,← h4,← ledger_eq_mask]
 · rw [← mask5,← h5,← ledger_eq_mask]
 · rw [← mask6,← h6,← ledger_eq_mask]
 · rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem l0:sparseLedger 0=ledgerRows[0]!:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem l1:sparseLedger 1=ledgerRows[1]!:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem l2:sparseLedger 2=ledgerRows[2]!:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem l3:sparseLedger 3=ledgerRows[3]!:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem l4:sparseLedger 4=ledgerRows[4]!:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem l5:sparseLedger 5=ledgerRows[5]!:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem l6:sparseLedger 6=ledgerRows[6]!:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem l7:sparseLedger 7=ledgerRows[7]!:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem l8:sparseLedger 8=ledgerRows[8]!:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem l9:sparseLedger 9=ledgerRows[9]!:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem l10:sparseLedger 10=ledgerRows[10]!:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem l11:sparseLedger 11=ledgerRows[11]!:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem l12:sparseLedger 12=ledgerRows[12]!:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem l13:sparseLedger 13=ledgerRows[13]!:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem l14:sparseLedger 14=ledgerRows[14]!:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem l15:sparseLedger 15=ledgerRows[15]!:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem l16:sparseLedger 16=ledgerRows[16]!:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem l17:sparseLedger 17=ledgerRows[17]!:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem l18:sparseLedger 18=ledgerRows[18]!:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem l19:sparseLedger 19=ledgerRows[19]!:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem l20:sparseLedger 20=ledgerRows[20]!:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem l21:sparseLedger 21=ledgerRows[21]!:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem l22:sparseLedger 22=ledgerRows[22]!:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem l23:sparseLedger 23=ledgerRows[23]!:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem l24:sparseLedger 24=ledgerRows[24]!:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem l25:sparseLedger 25=ledgerRows[25]!:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem l26:sparseLedger 26=ledgerRows[26]!:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem l27:sparseLedger 27=ledgerRows[27]!:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem l28:sparseLedger 28=ledgerRows[28]!:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem l29:sparseLedger 29=ledgerRows[29]!:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem l30:sparseLedger 30=ledgerRows[30]!:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem l31:sparseLedger 31=ledgerRows[31]!:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem l32:sparseLedger 32=ledgerRows[32]!:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem l33:sparseLedger 33=ledgerRows[33]!:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem l34:sparseLedger 34=ledgerRows[34]!:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem l35:sparseLedger 35=ledgerRows[35]!:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem l36:sparseLedger 36=ledgerRows[36]!:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem l37:sparseLedger 37=ledgerRows[37]!:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem l38:sparseLedger 38=ledgerRows[38]!:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem l39:sparseLedger 39=ledgerRows[39]!:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem l40:sparseLedger 40=ledgerRows[40]!:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem l41:sparseLedger 41=ledgerRows[41]!:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem l42:sparseLedger 42=ledgerRows[42]!:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem l43:sparseLedger 43=ledgerRows[43]!:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem l44:sparseLedger 44=ledgerRows[44]!:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem l45:sparseLedger 45=ledgerRows[45]!:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem l46:sparseLedger 46=ledgerRows[46]!:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem l47:sparseLedger 47=ledgerRows[47]!:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem l48:sparseLedger 48=ledgerRows[48]!:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem l49:sparseLedger 49=ledgerRows[49]!:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem l50:sparseLedger 50=ledgerRows[50]!:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem l51:sparseLedger 51=ledgerRows[51]!:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem l52:sparseLedger 52=ledgerRows[52]!:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem l53:sparseLedger 53=ledgerRows[53]!:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem l54:sparseLedger 54=ledgerRows[54]!:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem l55:sparseLedger 55=ledgerRows[55]!:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem l56:sparseLedger 56=ledgerRows[56]!:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem l57:sparseLedger 57=ledgerRows[57]!:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem l58:sparseLedger 58=ledgerRows[58]!:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem l59:sparseLedger 59=ledgerRows[59]!:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem l60:sparseLedger 60=ledgerRows[60]!:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem l61:sparseLedger 61=ledgerRows[61]!:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem l62:sparseLedger 62=ledgerRows[62]!:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem l63:sparseLedger 63=ledgerRows[63]!:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem l64:sparseLedger 64=ledgerRows[64]!:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem l65:sparseLedger 65=ledgerRows[65]!:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem l66:sparseLedger 66=ledgerRows[66]!:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem l67:sparseLedger 67=ledgerRows[67]!:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem l68:sparseLedger 68=ledgerRows[68]!:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem l69:sparseLedger 69=ledgerRows[69]!:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem l70:sparseLedger 70=ledgerRows[70]!:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem l71:sparseLedger 71=ledgerRows[71]!:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem l72:sparseLedger 72=ledgerRows[72]!:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem l73:sparseLedger 73=ledgerRows[73]!:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem l74:sparseLedger 74=ledgerRows[74]!:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem l75:sparseLedger 75=ledgerRows[75]!:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem l76:sparseLedger 76=ledgerRows[76]!:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem l77:sparseLedger 77=ledgerRows[77]!:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem l78:sparseLedger 78=ledgerRows[78]!:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem l79:sparseLedger 79=ledgerRows[79]!:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem l80:sparseLedger 80=ledgerRows[80]!:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem l81:sparseLedger 81=ledgerRows[81]!:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem l82:sparseLedger 82=ledgerRows[82]!:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem l83:sparseLedger 83=ledgerRows[83]!:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem l84:sparseLedger 84=ledgerRows[84]!:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem l85:sparseLedger 85=ledgerRows[85]!:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem l86:sparseLedger 86=ledgerRows[86]!:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem l87:sparseLedger 87=ledgerRows[87]!:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem l88:sparseLedger 88=ledgerRows[88]!:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem l89:sparseLedger 89=ledgerRows[89]!:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem l90:sparseLedger 90=ledgerRows[90]!:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem l91:sparseLedger 91=ledgerRows[91]!:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem l92:sparseLedger 92=ledgerRows[92]!:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem l93:sparseLedger 93=ledgerRows[93]!:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem l94:sparseLedger 94=ledgerRows[94]!:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem l95:sparseLedger 95=ledgerRows[95]!:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem l96:sparseLedger 96=ledgerRows[96]!:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem l97:sparseLedger 97=ledgerRows[97]!:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem l98:sparseLedger 98=ledgerRows[98]!:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem l99:sparseLedger 99=ledgerRows[99]!:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem l100:sparseLedger 100=ledgerRows[100]!:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem l101:sparseLedger 101=ledgerRows[101]!:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem l102:sparseLedger 102=ledgerRows[102]!:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem l103:sparseLedger 103=ledgerRows[103]!:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem l104:sparseLedger 104=ledgerRows[104]!:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem l105:sparseLedger 105=ledgerRows[105]!:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem l106:sparseLedger 106=ledgerRows[106]!:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem l107:sparseLedger 107=ledgerRows[107]!:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem l108:sparseLedger 108=ledgerRows[108]!:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem l109:sparseLedger 109=ledgerRows[109]!:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem l110:sparseLedger 110=ledgerRows[110]!:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem l111:sparseLedger 111=ledgerRows[111]!:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem l112:sparseLedger 112=ledgerRows[112]!:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem l113:sparseLedger 113=ledgerRows[113]!:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem l114:sparseLedger 114=ledgerRows[114]!:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem l115:sparseLedger 115=ledgerRows[115]!:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem l116:sparseLedger 116=ledgerRows[116]!:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem l117:sparseLedger 117=ledgerRows[117]!:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem l118:sparseLedger 118=ledgerRows[118]!:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem l119:sparseLedger 119=ledgerRows[119]!:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem l120:sparseLedger 120=ledgerRows[120]!:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem l121:sparseLedger 121=ledgerRows[121]!:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem l122:sparseLedger 122=ledgerRows[122]!:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem l123:sparseLedger 123=ledgerRows[123]!:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem l124:sparseLedger 124=ledgerRows[124]!:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem l125:sparseLedger 125=ledgerRows[125]!:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem l126:sparseLedger 126=ledgerRows[126]!:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem l127:sparseLedger 127=ledgerRows[127]!:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ledger_checked (c:Fin 128):ledger c=ledgerRows[c.val]!:=by
  rw [← sparseLedger_eq]
  fin_cases c
  · exact l0
  · exact l1
  · exact l2
  · exact l3
  · exact l4
  · exact l5
  · exact l6
  · exact l7
  · exact l8
  · exact l9
  · exact l10
  · exact l11
  · exact l12
  · exact l13
  · exact l14
  · exact l15
  · exact l16
  · exact l17
  · exact l18
  · exact l19
  · exact l20
  · exact l21
  · exact l22
  · exact l23
  · exact l24
  · exact l25
  · exact l26
  · exact l27
  · exact l28
  · exact l29
  · exact l30
  · exact l31
  · exact l32
  · exact l33
  · exact l34
  · exact l35
  · exact l36
  · exact l37
  · exact l38
  · exact l39
  · exact l40
  · exact l41
  · exact l42
  · exact l43
  · exact l44
  · exact l45
  · exact l46
  · exact l47
  · exact l48
  · exact l49
  · exact l50
  · exact l51
  · exact l52
  · exact l53
  · exact l54
  · exact l55
  · exact l56
  · exact l57
  · exact l58
  · exact l59
  · exact l60
  · exact l61
  · exact l62
  · exact l63
  · exact l64
  · exact l65
  · exact l66
  · exact l67
  · exact l68
  · exact l69
  · exact l70
  · exact l71
  · exact l72
  · exact l73
  · exact l74
  · exact l75
  · exact l76
  · exact l77
  · exact l78
  · exact l79
  · exact l80
  · exact l81
  · exact l82
  · exact l83
  · exact l84
  · exact l85
  · exact l86
  · exact l87
  · exact l88
  · exact l89
  · exact l90
  · exact l91
  · exact l92
  · exact l93
  · exact l94
  · exact l95
  · exact l96
  · exact l97
  · exact l98
  · exact l99
  · exact l100
  · exact l101
  · exact l102
  · exact l103
  · exact l104
  · exact l105
  · exact l106
  · exact l107
  · exact l108
  · exact l109
  · exact l110
  · exact l111
  · exact l112
  · exact l113
  · exact l114
  · exact l115
  · exact l116
  · exact l117
  · exact l118
  · exact l119
  · exact l120
  · exact l121
  · exact l122
  · exact l123
  · exact l124
  · exact l125
  · exact l126
  · exact l127
end OpenMath.A299896.BarHistogram
namespace OpenMath.A299896.CoreScan
open BarData
def coeffPoint (c:Fin 128) (i j k:ℕ):Vec:=
  shiftVector (ray (activeRay c 0)) i+shiftVector (ray (activeRay c 1)) j +
    shiftVector (ray (activeRay c 2)) k
def divide4 (p:Vec):Vec:=(p.1/4,p.2.1/4,p.2.2/4)
def divisible4 (p:Vec):Bool:=
  p.1%4 == 0 && p.2.1%4 == 0 && p.2.2%4 == 0
def widthAt (bound:ℕ) (c:Fin 128) (j:Fin 3) (r:ℕ):ℕ:=
  bound+1+variation (activeRay c j) - (if r=0 then 0 else 1)
def point (c:Fin 128) (r₀ r₁ r₂ m₀ m₁ m₂:ℕ):Vec:=
  divide4 (coeffPoint c r₀ r₁ r₂)+coeffPoint c m₀ m₁ m₂
def checkRowAt (bound:ℕ) (ok:Vec → Bool) (c:Fin 128) (r₀ r₁ r₂ m₀:ℕ):Bool:=
  (List.range (widthAt bound c 1 r₁)).all fun m₁=>
  (List.range (widthAt bound c 2 r₂)).all fun m₂=>
    let p:=point c r₀ r₁ r₂ m₀ m₁ m₂
    FastChart.locate p != c || ok p
def checkConeAt (bound:ℕ) (ok:Vec → Bool) (c:Fin 128):Bool:=
  (List.range 4).all fun r₀=>(List.range 4).all fun r₁=>(List.range 4).all fun r₂=>
    !divisible4 (coeffPoint c r₀ r₁ r₂) ||
      (List.range (widthAt bound c 0 r₀)).all fun m₀=>checkRowAt bound ok c r₀ r₁ r₂ m₀
theorem checkConeAt_point {bound:ℕ} {ok:Vec → Bool} {c:Fin 128} (h:checkConeAt bound ok c=true)
    {r₀ r₁ r₂ m₀ m₁ m₂:ℕ} (h₀:r₀ < 4) (h₁:r₁ < 4) (h₂:r₂ < 4)
    (hd:divisible4 (coeffPoint c r₀ r₁ r₂)=true)
    (hm₀:m₀ < widthAt bound c 0 r₀) (hm₁:m₁ < widthAt bound c 1 r₁) (hm₂:m₂ < widthAt bound c 2 r₂)
    (hc:FastChart.locate (point c r₀ r₁ r₂ m₀ m₁ m₂)=c) :
    ok (point c r₀ r₁ r₂ m₀ m₁ m₂)=true:=by
  simp only [checkConeAt,checkRowAt,List.all_eq_true,List.mem_range] at h
  specialize h r₀ h₀ r₁ h₁ r₂ h₂
  simp only [hd,Bool.not_true,Bool.false_or,List.all_eq_true,List.mem_range] at h
  simpa [hc] using h m₀ hm₀ m₁ hm₁ m₂ hm₂
abbrev width:=widthAt 3
abbrev checkRow:=checkRowAt 3
abbrev checkCone:=checkConeAt 3
theorem checkCone_point {ok:Vec → Bool} {c:Fin 128} (h:checkCone ok c=true)
    {r₀ r₁ r₂ m₀ m₁ m₂:ℕ} (h₀:r₀ < 4) (h₁:r₁ < 4) (h₂:r₂ < 4)
    (hd:divisible4 (coeffPoint c r₀ r₁ r₂)=true)
    (hm₀:m₀ < width c 0 r₀) (hm₁:m₁ < width c 1 r₁) (hm₂:m₂ < width c 2 r₂)
    (hc:FastChart.locate (point c r₀ r₁ r₂ m₀ m₁ m₂)=c) :
    ok (point c r₀ r₁ r₂ m₀ m₁ m₂)=true:=
  checkConeAt_point h h₀ h₁ h₂ hd hm₀ hm₁ hm₂ hc
end OpenMath.A299896.CoreScan
namespace OpenMath.A299896.CoreScan
open BarData
set_option maxRecDepth 10000 in
private theorem split_ray (v:Vec) {z:ℤ} (hz:0 ≤ z) :
    z • v=shiftVector v (z.toNat % 4)+(4:ℤ) • shiftVector v (z.toNat / 4):=by
  rw [shiftVector_eq_smul,shiftVector_eq_smul,← natCast_zsmul v (z.toNat % 4),
    ← natCast_zsmul v (z.toNat / 4),← mul_zsmul,← add_zsmul]
  congr 1
  omega
set_option maxRecDepth 10000 in
private theorem split_width {z:ℤ} {d B:ℕ} (ub:z ≤ 4*((B:ℤ)+d)) :
    z.toNat / 4 < B+1+d - (if z.toNat % 4=0 then 0 else 1):=by
  split_ifs <;> omega
set_option maxRecDepth 10000 in
private theorem divide_remainder {p a b:Vec} (h:(4:ℤ) • p=a+(4:ℤ) • b) :
    divisible4 a=true ∧ divide4 a+b=p:=by
  rcases p with ⟨px,py,pz⟩
  rcases a with ⟨ax,ay,az⟩
  rcases b with ⟨bx,by_,bz⟩
  have hx:=congrArg Prod.fst h
  have hy:=congrArg (fun v:Vec=>v.2.1) h
  have hz:=congrArg (fun v:Vec=>v.2.2) h
  simp at hx hy hz
  simp [divisible4,divide4,Prod.ext_iff]
  omega
set_option maxRecDepth 10000 in
theorem core_indicesAt (B:ℕ) {p:Vec} {c:Fin 128} (hc:hasPoint c p=true)
    (bound:∀ j,dot (row4 c j) p ≤ 4*((B:ℤ)+variation (activeRay c j))) :
    ∃ r₀ r₁ r₂ m₀ m₁ m₂,
      r₀ < 4 ∧ r₁ < 4 ∧ r₂ < 4 ∧ divisible4 (coeffPoint c r₀ r₁ r₂)=true ∧
      m₀ < widthAt B c 0 r₀ ∧ m₁ < widthAt B c 1 r₁ ∧ m₂ < widthAt B c 2 r₂ ∧
      point c r₀ r₁ r₂ m₀ m₁ m₂=p:=by
  let u (j:Fin 3):=dot (row4 c j) p
  let r (j:Fin 3):=(u j).toNat % 4
  let m (j:Fin 3):=(u j).toNat / 4
  have hn (j:Fin 3):0 ≤ u j:=(hasPoint_iff c p).mp hc j
  have hm (j:Fin 3):m j < widthAt B c j (r j):=split_width (bound j)
  have recon:(4:ℤ) • p=coeffPoint c (r 0) (r 1) (r 2) +
      (4:ℤ) • coeffPoint c (m 0) (m 1) (m 2):=by
    rw [reconstruct c p]
    change u 0 • _+u 1 • _+u 2 • _=_
    rw [split_ray _ (hn 0),split_ray _ (hn 1),split_ray _ (hn 2)]
    simp only [coeffPoint,smul_add,r,m]
    abel
  obtain ⟨div,eq⟩:=divide_remainder recon
  exact ⟨r 0,r 1,r 2,m 0,m 1,m 2,Nat.mod_lt _ (by decide),Nat.mod_lt _ (by decide),
    Nat.mod_lt _ (by decide),div,hm 0,hm 1,hm 2,eq⟩
set_option maxRecDepth 10000 in
theorem core_indices {p:Vec} {c:Fin 128} (hc:hasPoint c p=true)
    (inside:(foldIn c p).2.2=true) :
    ∃ r₀ r₁ r₂ m₀ m₁ m₂,
      r₀ < 4 ∧ r₁ < 4 ∧ r₂ < 4 ∧ divisible4 (coeffPoint c r₀ r₁ r₂)=true ∧
      m₀ < width c 0 r₀ ∧ m₁ < width c 1 r₁ ∧ m₂ < width c 2 r₂ ∧
      point c r₀ r₁ r₂ m₀ m₁ m₂=p:=by
  apply core_indicesAt 3 hc
  intro j
  simp only [foldIn,Bool.and_eq_true,decide_eq_true_eq] at inside
  fin_cases j
  · exact inside.1.1
  · exact inside.1.2
  · exact inside.2
set_option maxRecDepth 10000 in
theorem core_checked_of_cones {F:RationalFan (Fin 66) (Fin 128) Vec}
    (M:ChartModel F) (ok:Vec → Bool) (scan:∀ c,checkCone ok c=true)
    (p:Vec) (inside:(fold p).2.2=true):ok p=true:=by
  let c:=FastChart.locate p
  have hc:hasPoint c p=true:=FastChart.locates p
  rw [M.fold_eq_foldIn hc] at inside
  obtain ⟨r₀,r₁,r₂,m₀,m₁,m₂,hr₀,hr₁,hr₂,hd,hm₀,hm₁,hm₂,hp⟩:=core_indices hc inside
  have hloc:FastChart.locate (point c r₀ r₁ r₂ m₀ m₁ m₂)=c:=by rw [hp]
  have h:=checkCone_point (scan c) hr₀ hr₁ hr₂ hd hm₀ hm₁ hm₂ hloc
  simpa only [hp] using h
set_option maxRecDepth 10000 in
theorem core_checked_of_conesAt {F:RationalFan (Fin 66) (Fin 128) Vec}
    (M:ChartModel F) (B:ℕ) (ok:Vec → Bool) (scan:∀ c,checkConeAt B ok c=true)
    (p:Vec) (inside:F.coreAt B (fun i=>variation i) p):ok p=true:=by
  let c:=FastChart.locate p
  have hc:hasPoint c p=true:=FastChart.locates p
  have bound (j:Fin 3):dot (row4 c j) p ≤ 4*((B:ℤ)+variation (activeRay c j)):=by
    have hj:=inside (activeRay c j)
    rw [M.on_row c p hc j,div_le_iff₀ (by norm_num:(0:ℚ) < 4),mul_comm] at hj
    change (dot (row4 c j) p:ℚ) ≤ 4*((B:ℚ)+(variation (activeRay c j):ℚ)) at hj
    exact_mod_cast hj
  obtain ⟨r₀,r₁,r₂,m₀,m₁,m₂,hr₀,hr₁,hr₂,hd,hm₀,hm₁,hm₂,hp⟩:=core_indicesAt B hc bound
  have hloc:FastChart.locate (point c r₀ r₁ r₂ m₀ m₁ m₂)=c:=by rw [hp]
  have h:=checkConeAt_point (scan c) hr₀ hr₁ hr₂ hd hm₀ hm₁ hm₂ hloc
  simpa only [hp] using h
end OpenMath.A299896.CoreScan
namespace OpenMath.A299896.BarData
abbrev Form:=Fin 326
def formTable:Array (Fin 66 × Fin 128 × Nat):=#[
  (44,3,0xff07efc011a78401adf02063fb067c48),(44,4,0x9c8d03fe85857fe400fff9844c001f6),
  (44,0,0xf9fff038f8007f800f0026782001fc41),(44,60,0xf00890707ff041fd0003807dffc03c6),
  (55,0,0x3fe7f857fe500fff86cef803f7),(55,14,0xff0fe1c019e785198dc03e73fb467c40),
  (55,16,0xfffff03ff800278b8c003e79e145bc40),(55,3,0xe000fc707ff843ff00f1807dffc03ee),
  (55,53,0xff000fc007ff8419ccf01067dbf60040),(55,57,0x9dcf03ff8007ffe020cfe1844c00146),
  (41,0,0xff000fc007ff8419fdf00067dbbe6e09),(41,76,0x3fccf03ff87857fe400cfe39c6c00146),
  (41,75,0xfffff03ff8002f8b8c003e79e144bc40),(41,4,0xe000fc707ff843ff00f1807dffc03f6),
  (41,40,0xc00003f07f807fe400fff87ced003c6),(41,57,0xff2fe1c0180784018fc02071fb07fc40),
  (15,2,0xff000fc007ff8419fdf00067dbbe6e0c),(15,69,0xf1fff038f8007be00ff0e7f82003fc19),
  (15,26,0xfffff03ff800278b8c003e79e544bc40),(15,8,0xc0330fc00787b801bff301c6393fffb9),
  (15,1,0xff00e00019ef851f8c003e63fbc60c42),(15,51,0x40ff1fc03000f8003fffc1d82003fc39),
  (7,26,0xff1fc0f000f8e037ffc198242bffb9),(7,65,0xff0fe1c019e7851b8dc03e73fb463c40),
  (7,66,0xff000fc007ff841dfdf00067dbbe6e08),(7,97,0xfffff01b980027018d403e792106bc40),
  (7,1,0xfc0079798007ff30186183ffbbf),(7,98,0xf1fff03cf8007bc00ff0e7f82003fc19),
  (19,23,0xff0fe1c019ef85198dc03e73fbc63c40),(19,2,0xff1fc0f000f8e037ffc198202bffbd),
  (19,66,0xfffff03ff800278f8c003e79e144bc40),(19,62,0xc0330fc00797b801fff301c6393ffeb9),
  (19,1,0xfff03cf8007be00300e7f82401fc13),(32,7,0xff7038f8007be0033fc1f82001fdb9),
  (32,20,0xff00e1c017ff8419cc003867fbd60c40),(32,2,0x3fcef03ff80007fe00003e79e4c00446),
  (32,9,0xc0372fc01007a801bff00066312ffe39),(62,52,0xff0fe3c019e785198dd03e73fb463c40),
  (62,3,0xfff03ff8007be6020fff98244191ff),(62,61,0x3fe7f857fe700fff86cef803f6),
  (62,53,0x31fff03ff8007bc00320fe782001fc40),(62,106,0xe000d3f07fe043ec00c3e07dff803c6),
  (53,39,0x3fccf03ff87847fe400dfeb9c6c00146),(53,4,0xffffffc01807a801aff000793107fc19),
  (53,5,0xff000fc007ff8419fdf00067dbbe6e28),(53,40,0xfffff000f8007b018fc027782007fc00),
  (53,49,0xff0009c007ff841fc8021807dbfc03c6),(43,5,0xf1fff038f8007bc00ff0e7f82003fc39),
  (43,9,0xff00e03f0fff071fc8003e67dfd40246),(43,60,0xffffffc01807a801bff000793107fc09),
  (43,7,0x3fccf03ff87847fe400cfe39c6c001c6),(43,19,0xff00e9c011e784198dc02067fb2e2c40),
  (43,49,0x11fff03ff8007be2000fffb824409040),(3,41,0xf01e3fe6187ae6723fcb8c04b9c3bf),
  (3,6,0xff000fc007ff8419fdf00067dbbe6e48),(3,42,0xc0ff76c0f800fb002ff005f82003fc19),
  (3,44,0xfc007ff801ff0f31007dbfe03ae),(3,45,0xffffffc01807a801aff020793107fc09),
  (21,6,0xd0103fe0187be6720fff8804d803ff),(21,120,0xff230fc001878001bff00067392ffc39),
  (21,74,0xfc007ff843e700f0007dff803bf),(21,111,0xfff000f8007bc037f0c1f82003fc39),
  (10,6,0xf1fff038f8007bc00ff0e7f82003fc59),(10,67,0xfc007ffd87c73ffc1861ebb43bf),
  (10,74,0xffffffc01807ac01aff000793107fc09),(10,22,0xf01e3fe6187ae6723fc18c04f9c3bf),
  (10,30,0xc0000fc007a78001bff00047db3ffe39),(10,44,0xff103ff8007be0022fdf982401d1b9),
  (27,48,0xf1fff038f8007bc00ff5e7f82003fc19),(27,7,0xff000fc007ff8419fdf00067dbbe6e88),
  (27,8,0xff00e03f0fff071fc8003e67dfd40146),(27,49,0xf6230fc001878001bff20067392ffc39),
  (27,51,0xff4cf03fd86807ff80083e71c7c00042),(47,9,0xfff03ff8007be6020fff98244193f7),
  (47,34,0xff0fe1c019e785198dc03e77fb463c40),(47,21,0xffffffc01807a801aff000793127fc09),
  (47,20,0x3fccf03ff87847fe400cfe39c6d00146),(47,19,0xff7000f8007bc037f0c1f8200bfc39),
  (47,90,0xff00e03f1ff8071f88003e71dbc40040),(46,12,0xf11e3fe6187ae6723fc18c04b9d3bf),
  (46,10,0xff00e03f0fff071fc8003e67dfd40446),(46,13,0xfc007ffd87473ffc1861ebb63bf),
  (46,29,0x3fcef03ff87847fe400cfe39e6c00146),(46,11,0xe000fc007ff841ffc000007dbfe0b86),
  (50,10,0xfff03ff8007be6020fff98244195f7),(50,59,0xe000fc707ff843ff80f1807dffc03e6),
  (50,58,0xfc007ffd87477ffc1861ebb43bf),(50,38,0x3fccf03ff87847fe400cfe79c6c00146),
  (50,11,0xf11e24e00078e0733fc1880439fbbf),(50,126,0xff00803f07f8073fc0083e07dfd00146),
  (33,29,0xff103cf0007ae0723fc1982419d3bf),(33,37,0xff0009c007ff841fc8001867dbfc03c6),
  (33,10,0xfc0079798007ff30186183fffbd),(33,109,0x900f03fe87847fe400cfe10c6d003c6),
  (58,13,0xfff03ff8007be6020fff982441b1f7),(58,17,0xe000fc707ff843ff00f1807dffe03e6),
  (58,58,0xff00e03f0fff071fcc003e67dfd40046),(58,54,0xfc607fc507670ffc1860eb803bf),
  (58,11,0x3fcef03ff80007fe00003e79e4c00c42),(58,56,0xf01e3fe6187ae6733fc18c04b9c3bf),
  (54,12,0xff000fc007ff8419fdf00067dbbe7e08),(54,117,0xf8103fe8587bfe400fff9804d003f6),
  (54,112,0xff4ff03f9868071f88003e71fbc40440),(54,15,0xfc007ffd87473ffc1861ebbc3bf),
  (45,12,0x39fff03ff80067fe0000fe3864c09042),(45,14,0xfc007ff801ff1f30007dbfe43ae),
  (45,13,0xff00e00019ef851f8c003e63fbc62c40),(45,16,0x3fe6587afe720fc18c04f903bf),
  (63,52,0xe000fc707ff843ff09f1807dffc03e6),(63,14,0xfff03ff8007be6020fff982441d1f7),
  (63,54,0xff0ee01b1863871b8c403e71fb460c40),(63,53,0xd0103fe0187be6722fdf8804d803bf),
  (63,56,0xfffff03ff800278b8d003e79e144bc40),(42,15,0xff2fe1c019e785198dc03e73fb46bc40),
  (42,75,0x3fe7f85ffe500fff86cef803f6),(42,16,0xff000fc007ff8419fdf00067dbbf6e08),
  (42,77,0x3fdcf03ff87867fe400cfe39c6c00146),(42,57,0xfc007ff803e720f0007dff803bf),
  (49,17,0xb00fe46610f8e073ffc18c043bc3bf),(49,18,0xff4cf03fd86807ff88003e71c7c40042),
  (49,58,0xfff03cf8007be00700e7f82401fc11),(49,80,0x92707ff04fe500f1807dff803e6),
  (65,55,0xf01e7fe6187ae672bfc18c04b9c3bf),(65,17,0xfffff03ff800278b8c003e79e146bc40),
  (65,79,0xff00e03f0fff871fc8003e67dfd40046),(65,54,0x31fff03ff8007bc00340fe782001fc40),
  (65,103,0xe0009bf07fe043ec00c3e07dff803c6),(52,18,0xf1fff038f8007bc10ff0e7f82007fc19),
  (52,28,0x3fe7f857fe500fff86def803f6),(52,80,0xff1fc0f001f8e037ffc198202bffb9),
  (52,24,0x3fccf03ff87847fec00cfe39c7c00146),(52,81,0xf24661e78e4723fc18e04b943bf),
  (61,18,0xfc007ffd87473ffc1861ebf43bf),(61,127,0xbfccf03ff87847fe400cfe39c6c00146),
  (61,59,0xff1fc0f000f8e03fffc198202bffb9),(61,64,0xf00803f07f807ffc00c3e07dfd003c6),
  (61,126,0x40ff7038f8007be0033fc1f82001fc39),(56,21,0xff00e03f0fff071fc8003e67dff40046),
  (56,61,0xf1fff038f8007bc02ff0e7f82003fc19),(56,60,0xfff03ff8007be6120fff98244191f7),
  (56,106,0xfffff6c01801a1018df024792107fc00),(56,19,0x900d03fe87847fe400cfe10c6d803c6),
  (56,107,0xff0fe9c019e785198dc03e73fb463c40),(34,20,0xff1fc0f000f8e037ffc198203bffb9),
  (34,84,0xff4ef03f9878071f88003e71fbc40440),(34,89,0xff0fe1c01be785198dc03e73fb463c40),
  (34,62,0xfff03ff8007be6420fff98244191f7),(34,90,0xc0ff0fc01407b8013ff001ce202ffc39),
  (48,33,0xf00d03fcff807fe400c3e17ced00146),(48,104,0xc0ff7fc0f800fb002ff001f82003fc19),
  (48,21,0xf8103fe8007be6720fc198043983bf),(48,82,0xff4ff000980787098c003e71fb463c40),
  (20,22,0x31fff03ff8007bc20300fe782041fc40),(20,23,0xfc007ff8011fff300061bbffab9),
  (20,66,0xf11e24e00078e4733fc1880439f3bf),(20,67,0xff2fe1c0180784098dc02071fb07fc40),
  (2,43,0xf1fff039f8007bc00ff0eff82003fc19),(2,22,0xff000fc007ff8419fdf00067dbfe6e08),
  (2,65,0xfc007ffd87673ffc1861ebb43bf),(2,44,0xff07efc011a784018df03063fb067c40),
  (2,97,0xb00fe6661078e073ffc18c0439c3bf),(11,23,0xfff03ff8007be6020fff9824c191f7),
  (11,86,0xff272fc011e78001adf00067bb27fc08),(11,83,0xb10fc0261cf86073ffc18e003bf3bd),
  (11,68,0xfffff03ff800279b8c003e79e144bc40),(36,24,0xfffff000f8007b018fc026792107fc00),
  (36,25,0xe2767f878f6720fc18e0eb803bf),(36,28,0xb30fc02007f8003ff3018e302ffeb9),
  (36,31,0x9dcf03ff8007ffe000cfe18c4c00146),(40,24,0xfc007ffd87473ffc1861fbb43bf),
  (40,121,0xf3fff038f8007bc00ff0e7f82003fc19),(40,32,0x3fe7f857fe500fff87cef803f6),
  (40,63,0xc0ff3fc03001f801bff001f82007fc39),(40,122,0xdc8d03fe85857fe400fff9844c001c6),
  (39,25,0xfffff03ff800278b8c003e79e344bc40),(39,87,0xf01e3fe6987ae6723fc18c04b9c3bf),
  (39,27,0xffffffc01807a801aff000793907fc09),(39,85,0xd8103fe8787bfe400fff9804d003f6),
  (39,88,0xc0ff0fc01107b8013ff001ce202ffc39),(23,25,0xc0330fc007a7b801bff301c63b3ffeb9),
  (23,67,0xfff03ff8007bee020fff98244191f7),(23,31,0xffffffc01807a801aff00079b107fc09),
  (23,68,0xf01e3fe6587af6723fc18c04b9c3bf),(23,30,0xf9fff038f8007f800f0026786001fc40),
  (16,69,0x310fc00607f8603fffc186003ffbb9),(16,98,0xff0ee03f1863871b8c003e71fb460c40),
  (16,26,0xe000fc007ff841ffc000007dffe0386),(16,71,0xf1fff000f801fb810ff000782007fc09),
  (51,27,0x3fccf03ff87847fe400cfe39cec00146),(51,82,0xff1fc0f004f8e037ffc198202bffb9),
  (51,28,0xfffff03ff800278b8c003e79f144bc40),(51,33,0xf01e3fe6187ae6723fc18e04b9c3bf),
  (51,81,0xf1fff000f803fb010ff000782007fc09),(51,88,0x103fe7f853fe400fff8804d003f6),
  (31,29,0xff000fc007ff8419fdf00067fbbe6e08),(31,114,0xdc103fe8587bfe400fff9804d003f6),
  (31,113,0xb30fc02614f86073ffc18e003bf3bd),(31,92,0xff00e03f1fff071fc8003e67dfd40046),
  (24,31,0xfc007ffd87473ffc1869ebb43bf),(24,123,0xf9fff038f8007bc00ff0e7f82003fc19),
  (24,74,0xfff03ff8007fe6020fff98244191f7),(24,32,0xc0330fc00787b801bff301c7393ffeb9),
  (24,30,0x3fe6587afe720fc18c44f803bf),(24,122,0xf6ff3fc01001b801aff001782007fc19),
  (60,87,0x3fccf03ffaf847fe400cfe39c6c00146),(60,33,0xffffffc01807a801aff0007b3107fc09),
  (60,34,0xff1fc0f000f8e037ffc19c202bffb9),(60,88,0xfffff000190385018dc02671fb06bc40),
  (60,90,0xff103ce4007ae0723fc1980419d3bf),(14,35,0xc0b30fc00787b801bff301ce393ffeb9),
  (14,95,0xff00e03f8fff071fc8003e67dfd40046),(14,93,0xfc027ffd87473ffc1861ebb43bf),
  (14,108,0xff4ff1c019e785198dc03e73fb463c40),(14,94,0x92747fe04fe500f1807dff803e6),
  (29,35,0xfffff0001803a5018dc02679fb06bc40),(29,76,0xf0707fe507e700fc187dff803b6),
  (29,75,0xc0000fc007a78801bff000479b3ffe39),(29,93,0x3f00f03fe87807fec0003e31dfc00046),
  (26,35,0x3fe7f857fe500fff8ecef803f6),(26,116,0xff372fc011a78001adf00067bb27fc08),
  (26,119,0xffcef03f9868071f88003e71fbc40440),(26,77,0xfc007fff87473ffc1861ebb43bf),
  (5,36,0xff00e03f0fff071fc8003e77dfd40046),(5,118,0xf10fc02614f86073ffc18e003bf3bd),
  (5,115,0xff2f2fc011a78001adf00067bb27fc08),(5,108,0x103fe7f857fe500fff86cef803f6),
  (18,36,0xf81e3fe6187ae6723fc19c04b9c3bf),(18,109,0xff002fc007ff8419fdf00067dbbe6e08),
  (18,91,0x3feff857fe500fff86cef803f6),(18,92,0xc0370fc01787b801bff301c6393ffeb9),
  (18,110,0xf00c90707ff041fc0003807dffc03c6),(17,36,0xc0ff1fc01007b8013ff001de202ffc39),
  (17,72,0xe00093f07fe073ec00c3e07dff803c6),(17,95,0xf24e61c78e4723fc18e04b943bf),
  (17,91,0xff00e9c019e784198dc02067fb262c40),(38,125,0xae000fc707ff843ff00f1807dffc03e6),
  (38,37,0xfff03ff8007be6020fffb8244191f7),(38,38,0xff1fc0f000f8e037ffc1d8202bffb9),
  (38,124,0x19c8d03fe85857fe400fff9844c001c6),(38,126,0x40310fc00607f8003fffc186003ffbb9),
  (22,37,0xc0330fc00787b801bff301e6393ffeb9),(22,111,0x803fe7f857fe500fff86cef803f6),
  (22,109,0xff3fc0f000f8e037ffc198202bffb9),(22,120,0xf000fc707ff843ff00f1807dffc03e6),
  (22,110,0xf8503fe8007be6720fc198041983bf),(22,124,0xf6000fc007ff8011fdf200079bbe42a8),
  (25,39,0xe000fc707ff843ff00f5887dffc03e6),(25,76,0xffffffc01807b801aff000793107fc09),
  (25,47,0xff4cf03fd86807ff8000be71c7c00042),(25,40,0xf6230fc001878001bff00167392ffc39),
  (25,78,0xfffff03ff800678b8c003e79e144bc40),(28,39,0xf2ff3fc01001b801aff001f82007fc19),
  (28,50,0xbf00803f07f8073fc00c3e07dfd00146),(28,46,0xfffff03ff80067c20000fe7820409440),
  (28,48,0xe6000fc007ff8011fdf300079bbe42a8),(8,41,0xfffff2c01801a1018df026792107fc00),
  (8,96,0xfc707fc507670bfc1860eb803bf),(8,43,0xff000fc007ff8419ccd01867dbf60040),
  (8,100,0xff1678f0007ae033ffc1982001f1b9),(1,41,0xe000fd707ff843ff00f1a07dffc03e6),
  (1,72,0xffffffc01807a901aff000793107fc09),(1,73,0xff1fc0f000fae037ffc198202bffb9),
  (1,42,0xff07efc011a784018df02463fb067c40),(1,99,0xb00fec661078e073ffc18c0439c3bf),
  (9,45,0xe000fc707ff843ff00f3807dffc03e6),(9,91,0xff1fc0f800f8e037ffc198202bffb9),
  (9,111,0xff008fc007ff8419fdf00067dbbe6e08),(9,42,0xc3f07f850fe700fdf860ef803b6),
  (9,72,0xf01e3fe6187be6723fc18c04b9c3bf),(9,110,0xc0376fc01007a801bff00066312ffc39),
  (4,46,0xc0330fc00787b801bff741c6393ffeb9),(4,69,0xff00e03f0fff073fc8003e67dfd40046),
  (4,47,0xfffff000f8007b018fc0a6782007fc00),(4,51,0xff0009c007ff841fc8081807dbfc03c6),
  (4,70,0xfffff03ff80027cb8c003e79e144bc40),(13,70,0xe000fc707ff847ff00f1807dffc03e6),
  (13,93,0xffffffc03807a801aff000793107fc09),(13,71,0xff00e03f0fff079fc8003e67dfd40046),
  (13,47,0xfc007ff801071ffc1861bbe43bd),(13,78,0xc0330fc00787f801bff301c6393ffeb9),
  (13,94,0xff4ff000d80387098c003e71fb463c40),(57,52,0xff103ff8007be0023fcf982401d1b9),
  (57,102,0xff0081d307ff841fc8003e67dbd40040),(57,55,0xfffff019980027018dc03e792106bc40),
  (57,105,0xe3f07f850fe700fdb860ef803b6),(37,64,0x310fc00607f8013fffc186003ffbb9),
  (37,121,0xe00003f07f807fe400ffe87ced003c6),(37,125,0x31fff03ff8007be2000dffb824409040),
  (37,127,0xc0ff1fc03000f8003ff7c1d82003fc39),(37,63,0xf0707fe007ef00fc187dff803b6),
  (6,71,0xfc007ffd8f473ffc1861ebb43bf),(6,73,0xff0fe1c019e787198dc03e73fb463c40),
  (6,95,0xffffffc09807a801aff000793107fc09),(6,99,0xff00819b07ff841fc8003e67dbd40040),
  (6,94,0xb30fc06007f8003ff3018e202ffeb9),(6,101,0xe000fe707ff843ff00f1807dffc03e6),
  (59,79,0xf1fff038f800fbc00ff0e7f82003fc19),(59,82,0x3fe7fc57fe500fff86cef803f6),
  (59,80,0xfffff03ff801278b8c003e79e144bc40),(59,103,0xff16e8f0007ae033ffc1982001f1b9),
  (59,81,0x3f00f03fc87a07fec0003e31dfc00046),(59,104,0xf01f3fe6187ae6723fc18c04b9c3bf),
  (35,83,0x39fff03ff84867fe0000fe3864c00042),(35,87,0xff3f2fc011878001adf000633907fc08),
  (35,89,0xf30fc02600f86033ffc18c003bf3b9),(35,84,0xff103ce0107ae0723fc1980419d3bf),
  (35,85,0xfffff000182385018dc02671fb06bc40),(0,96,0xff0fe1d119e785198dc03e73fb463c40),
  (0,98,0xfc407ffd87473ffc1861ebb43bf),(0,99,0xc0ff76c8f800fb002ff001f82003fc19),
  (0,97,0xfc207ff801ff0f30007dbfe03ae),(0,101,0xff1fe0f000f8e037ffc198202bffb9),
  (64,102,0xf1fff278f8007bc00ff0e7f82003fc19),(64,104,0xff00e13f0fff071fc8003e67dfd40046),
  (64,106,0xd0143fe0187be6720fdf8804d803bf),(64,103,0xff0ee09b1863871b8c003e71fb460c40),
  (64,107,0x83fe7f857fe500fff86cef803f6),(30,112,0x210fc007ff8001fff300061b3ffab9),
  (30,115,0xf48d03fcff807fe400c3e11ced00146),(30,113,0xff06e1c017ff84198c003867fbc60c40),
  (30,116,0x900e2767f878f6720fc18e04b803bf),(12,121,0xe2330fc00787b801bff301c6393ffeb9),
  (12,120,0x1fff03ff8007be6020fff98244191f7),(12,122,0x4000f0707fe007e700fc187dff803b6),
  (12,123,0x800003fe7f857fe500fff86cef803f6),(12,124,0x10ff7038f8007be0033fc1f82001fc39)]
def incidenceTable:Array (Nat):=#[
  0x3f000000000000000000000000,0x18000003000000060000000000,0x3000000020000180000400000,0x3e0000000040,
  0x60000cc00000000000,0x481000000000000000001000000000,0x28c00002800000000000000000,0x6000000060000000004000002,
  0x110000000000000a0000000000,0xc000080001000000240000000000,0x4080000100040400040,0x4800100000000000800000,
  0x3f000000000000000000000000000000,0x600040c00000800000000000,0xc01000e00000000000000800000000,0x200008000004000106,
  0x24000000e00000000004000000,0x1000880003000000001000000000,0xc6000180000000000001000000000,0x1800044000000000800006,
  0x1e0000000000c00000,0x9008000000004000000200000000040,0x1100e000000000000000002000000000,0x60001800000000c2000000,
  0xc0000000000040000000001c0000000,0x50000000c18000000000,0x900000000020000000000800000000,0xf000000000180,
  0x5408000000000,0x200078000000000800000000,0xff0000000000000000000000000000,0x60000100000000000000020000000,
  0x4000000000100384,0x2000100000000000006020000400,0x61000004000000000100000,0x2f800000000000000000000,
  0x19b000000,0xa2000000000000018000000000000000,0xf0000000000000000000006000000000,0x1a00000000000000a000000,
  0x6000000000000008000000101000000,0x18000200010000000011,0x300000000028000200000000018000,0x10020000000802a0,
  0x3000000000000039,0x10000000001f000,0x30000000000000000000020003c00,0x40000000000000400380200,
  0x900000400000000000600200000,0x180000c00000000060000,0x40000000000000000c00004000000c00,0x10600000000000218000000,
  0x300018000000011040000,0x3018000000030,0x210000000000000000000000009000,0x220000000014009,
  0xc00000000003000000000280000,0x240000000000090000000000000,0x540000000022800,0x180000780000000000000000000,
  0x78000000000000600000000,0xc0000000000000010800000000040000,0x600000000002030000000000008,0x1f0000000004000,
  0xfc0000000000000000000000000,0xc00000800000c0000000020000]
def selectionTable:Array (List Form):=#[
  [0,1,2,3],[4,5,6,7,8,9],[10,11,12,13,14,15],[16,17,18,19,20,21],[22,23,24,25,26,27],[28,29,30,31,32],[16,17,18,19,20,21],[28,29,30,31,32],
  [33,34,35,36],[37,38,39,40,41],[4,5,6,7,8,9],[0,1,2,3],[42,43,44,45,46],[0,1,2,3],[10,11,12,13,14,15],[42,43,44,45,46],
  [47,48,49,50,51,52],[0,1,2,3],[53,54,55,56,57],[58,59,60,61],[62,63,64,65,66,67],[68,69,70,71,72],[33,34,35,36],[47,48,49,50,51,52],
  [68,69,70,71,72],[16,17,18,19,20,21],[33,34,35,36],[73,74,75,76,77,78],[47,48,49,50,51,52],[33,34,35,36],[79,80,81,82,83],[84,85,86,87,88,89],
  [90,91,92,93],[79,80,81,82,83],[94,95,96,97,98,99],[84,85,86,87,88,89],[79,80,81,82,83],[100,101,102,103],[104,105,106,107],[79,80,81,82,83],
  [104,105,106,107],[94,95,96,97,98,99],[108,109,110,111,112],[104,105,106,107],[4,5,6,7,8,9],[113,114,115,116,117],[104,105,106,107],[100,101,102,103],
  [113,114,115,116,117],[4,5,6,7,8,9],[104,105,106,107],[118,119,120,121],[94,95,96,97,98,99],[122,123,124,125,126],[127,128,129,130,131],[132,133,134,135,136],
  [118,119,120,121],[137,138,139,140,141,142],[47,48,49,50,51,52],[73,74,75,76,77,78],[143,144,145,146,147],[73,74,75,76,77,78],[33,34,35,36],[148,149,150,151],
  [137,138,139,140,141,142],[73,74,75,76,77,78],[152,153,154,155],[156,157,158,159,160],[62,63,64,65,66,67],[161,162,163,164],[28,29,30,31,32],[152,153,154,155],
  [165,166,167,168],[169,170,171,172,173],[127,128,129,130,131],[165,166,167,168],[174,175,176,177,178],[179,180,181,182,183],[184,185,186,187],[22,23,24,25,26,27],
  [16,17,18,19,20,21],[188,189,190,191,192,193],[174,175,176,177,178],[165,166,167,168],[188,189,190,191,192,193],[165,166,167,168],[127,128,129,130,131],[194,195,196,197],
  [79,80,81,82,83],[90,91,92,93],[198,199,200,201,202,203],[179,180,181,182,183],[62,63,64,65,66,67],[198,199,200,201,202,203],[165,166,167,168],[179,180,181,182,183],
  [198,199,200,201,202,203],[169,170,171,172,173],[165,166,167,168],[204,205,206,207,208],[188,189,190,191,192,193],[148,149,150,151],[204,205,206,207,208],[148,149,150,151],
  [73,74,75,76,77,78],[209,210,211,212,213],[214,215,216,217],[218,219,220,221],[222,223,224,225],[226,227,228,229,230],[231,232,233,234],[235,236,237,238,239],
  [240,241,242,243,244,245],[90,91,92,93],[235,236,237,238,239],[90,91,92,93],[84,85,86,87,88,89],[42,43,44,45,46],[246,247,248,249,250],[251,252,253,254],
  [42,43,44,45,46],[10,11,12,13,14,15],[246,247,248,249,250],[53,54,55,56,57],[255,256,257,258],[259,260,261,262,263],[53,54,55,56,57],[259,260,261,262,263],
  [264,265,266,267,268,269],[53,54,55,56,57],[156,157,158,159,160],[255,256,257,258],[53,54,55,56,57],[62,63,64,65,66,67],[156,157,158,159,160],[53,54,55,56,57],
  [264,265,266,267,268,269],[58,59,60,61],[270,271,272,273,274],[251,252,253,254],[246,247,248,249,250],[270,271,272,273,274],[246,247,248,249,250],[275,276,277,278,279,280],
  [68,69,70,71,72],[42,43,44,45,46],[251,252,253,254],[68,69,70,71,72],[47,48,49,50,51,52],[42,43,44,45,46],[68,69,70,71,72],[251,252,253,254],
  [270,271,272,273,274],[68,69,70,71,72],[270,271,272,273,274],[16,17,18,19,20,21],[108,109,110,111,112],[37,38,39,40,41],[281,282,283,284],[108,109,110,111,112],
  [4,5,6,7,8,9],[37,38,39,40,41],[108,109,110,111,112],[122,123,124,125,126],[94,95,96,97,98,99],[108,109,110,111,112],[281,282,283,284],[122,123,124,125,126],
  [108,109,110,111,112],[94,95,96,97,98,99],[104,105,106,107],[113,114,115,116,117],[10,11,12,13,14,15],[4,5,6,7,8,9],[118,119,120,121],[84,85,86,87,88,89],
  [94,95,96,97,98,99],[118,119,120,121],[132,133,134,135,136],[84,85,86,87,88,89],[137,138,139,140,141,142],[0,1,2,3],[47,48,49,50,51,52],[137,138,139,140,141,142],
  [37,38,39,40,41],[0,1,2,3],[143,144,145,146,147],[33,34,35,36],[28,29,30,31,32],[285,286,287,288,289],[127,128,129,130,131],[169,170,171,172,173],
  [285,286,287,288,289],[132,133,134,135,136],[127,128,129,130,131],[152,153,154,155],[22,23,24,25,26,27],[156,157,158,159,160],[152,153,154,155],[28,29,30,31,32],
  [22,23,24,25,26,27],[179,180,181,182,183],[152,153,154,155],[62,63,64,65,66,67],[179,180,181,182,183],[161,162,163,164],[152,153,154,155],[184,185,186,187],
  [16,17,18,19,20,21],[270,271,272,273,274],[184,185,186,187],[270,271,272,273,274],[275,276,277,278,279,280],[184,185,186,187],[275,276,277,278,279,280],[290,291,292,293,294,295],
  [231,232,233,234],[264,265,266,267,268,269],[259,260,261,262,263],[231,232,233,234],[259,260,261,262,263],[290,291,292,293,294,295],[198,199,200,201,202,203],[62,63,64,65,66,67],
  [58,59,60,61],[214,215,216,217],[10,11,12,13,14,15],[113,114,115,116,117],[214,215,216,217],[246,247,248,249,250],[10,11,12,13,14,15],[214,215,216,217],
  [113,114,115,116,117],[218,219,220,221],[214,215,216,217],[275,276,277,278,279,280],[246,247,248,249,250],[296,297,298,299,300,301],[118,119,120,121],[122,123,124,125,126],
  [296,297,298,299,300,301],[127,128,129,130,131],[118,119,120,121],[296,297,298,299,300,301],[188,189,190,191,192,193],[127,128,129,130,131],[296,297,298,299,300,301],[148,149,150,151],
  [188,189,190,191,192,193],[302,303,304,305,306],[28,29,30,31,32],[161,162,163,164],[302,303,304,305,306],[143,144,145,146,147],[28,29,30,31,32],[302,303,304,305,306],
  [179,180,181,182,183],[174,175,176,177,178],[302,303,304,305,306],[161,162,163,164],[179,180,181,182,183],[204,205,206,207,208],[302,303,304,305,306],[174,175,176,177,178],
  [204,205,206,207,208],[174,175,176,177,178],[188,189,190,191,192,193],[204,205,206,207,208],[143,144,145,146,147],[302,303,304,305,306],[204,205,206,207,208],[73,74,75,76,77,78],
  [143,144,145,146,147],[226,227,228,229,230],[264,265,266,267,268,269],[231,232,233,234],[226,227,228,229,230],[194,195,196,197],[90,91,92,93],[209,210,211,212,213],
  [275,276,277,278,279,280],[214,215,216,217],[209,210,211,212,213],[290,291,292,293,294,295],[275,276,277,278,279,280],[209,210,211,212,213],[231,232,233,234],[290,291,292,293,294,295],
  [307,308,309,310,311],[255,256,257,258],[156,157,158,159,160],[307,308,309,310,311],[156,157,158,159,160],[22,23,24,25,26,27],[307,308,309,310,311],[22,23,24,25,26,27],
  [184,185,186,187],[307,308,309,310,311],[290,291,292,293,294,295],[259,260,261,262,263],[307,308,309,310,311],[259,260,261,262,263],[255,256,257,258],[307,308,309,310,311],
  [184,185,186,187],[290,291,292,293,294,295],[312,313,314,315,316],[122,123,124,125,126],[281,282,283,284],[312,313,314,315,316],[296,297,298,299,300,301],[122,123,124,125,126],
  [312,313,314,315,316],[148,149,150,151],[296,297,298,299,300,301],[312,313,314,315,316],[281,282,283,284],[37,38,39,40,41],[312,313,314,315,316],[37,38,39,40,41],
  [137,138,139,140,141,142],[312,313,314,315,316],[137,138,139,140,141,142],[148,149,150,151],[222,223,224,225],[231,232,233,234],[209,210,211,212,213],[240,241,242,243,244,245],
  [226,227,228,229,230],[90,91,92,93],[240,241,242,243,244,245],[264,265,266,267,268,269],[226,227,228,229,230],[240,241,242,243,244,245],[58,59,60,61],[264,265,266,267,268,269],
  [317,318,319,320],[100,101,102,103],[79,80,81,82,83],[317,318,319,320],[79,80,81,82,83],[194,195,196,197],[317,318,319,320],[194,195,196,197],
  [226,227,228,229,230],[317,318,319,320],[226,227,228,229,230],[222,223,224,225],[317,318,319,320],[218,219,220,221],[113,114,115,116,117],[317,318,319,320],
  [113,114,115,116,117],[100,101,102,103],[317,318,319,320],[222,223,224,225],[209,210,211,212,213],[317,318,319,320],[209,210,211,212,213],[218,219,220,221],
  [321,322,323,324,325],[58,59,60,61],[240,241,242,243,244,245],[321,322,323,324,325],[285,286,287,288,289],[169,170,171,172,173],[321,322,323,324,325],[169,170,171,172,173],
  [198,199,200,201,202,203],[321,322,323,324,325],[198,199,200,201,202,203],[58,59,60,61],[235,236,237,238,239],[321,322,323,324,325],[240,241,242,243,244,245],[235,236,237,238,239],
  [285,286,287,288,289],[321,322,323,324,325],[235,236,237,238,239],[84,85,86,87,88,89],[132,133,134,135,136],[235,236,237,238,239],[132,133,134,135,136],[285,286,287,288,289]]
def formRay (g:Form):Fin 66:=(formTable[g.val]!).1
def owner (g:Form):Fin 128:=(formTable[g.val]!).2.1
def cover (g:Form):Nat:=(formTable[g.val]!).2.2
def incident (i:Fin 66):Nat:=incidenceTable[i.val]!
def candidates (c:Fin 128) (j:Fin 3):List Form:=selectionTable[3*c.val+j.val]!
def coverUnion:List Form → Nat
  | []=>0
  | g :: gs=>cover g ||| coverUnion gs
end OpenMath.A299896.BarData
namespace OpenMath.A299896.BarData
def low4 (t i:Fin 66):ℤ:=if t=i then 4 else 0
set_option maxRecDepth 65536 in
theorem incident_checked:∀ (c:Fin 128) (t:Fin 3),
    (incident (activeRay c t)).testBit c.val=true:=by decide +kernel
set_option maxRecDepth 65536 in
theorem cover_checked:∀ (c:Fin 128) (j:Fin 3),
    coverUnion (candidates c j)=2^128-1:=by decide +kernel
def majorizes (c:Fin 128) (j:Fin 3) (g:Form):Prop:=
  formRay g=activeRay c j ∧ ∀ t:Fin 3,
    low4 (activeRay c t) (formRay g) ≤ dot (extRow4 (owner g) (formRay g)) (ray (activeRay c t))
instance:Decidable (majorizes c j g):=by unfold majorizes; infer_instance
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem sources_checked:∀ (c:Fin 128) (j:Fin 3),
    (candidates c j).all (fun g=>decide (majorizes c j g))=true:=by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem targets_checked:∀ (g:Form) (b:Fin 66),
    (cover g &&& incident b)=0 ∨
    dot (extRow4 (owner g) (formRay g)) (ray b) ≤ low4 b (formRay g):=by decide +kernel
private theorem choose_cover (forms:List Form) (d:Fin 128)
    (h:(coverUnion forms).testBit d.val=true) :
    ∃ g ∈ forms,(cover g).testBit d.val=true:=by
  induction forms with
  | nil=>simp [coverUnion] at h
  | cons g gs ih=>
    simp only [coverUnion,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with hg | hgs
    · exact ⟨g,List.mem_cons_self,hg⟩
    · obtain ⟨f,hmem,hf⟩:=ih hgs
      exact ⟨f,List.mem_cons_of_mem _ hmem,hf⟩
theorem integral_sandwich (c:Fin 128) (j:Fin 3) (d:Fin 128) :
    ∃ k:Fin 128,(∀ t,low4 (activeRay c t) (activeRay c j) ≤
       dot (extRow4 k (activeRay c j)) (ray (activeRay c t))) ∧
       ∀ t,dot (extRow4 k (activeRay c j)) (ray (activeRay d t)) ≤ low4 (activeRay d t) (activeRay c j):=by
  have hb:(coverUnion (candidates c j)).testBit d.val=true:=by
    rw [cover_checked,Nat.testBit_two_pow_sub_one]; simp
  obtain ⟨g,hmem,hd⟩:=choose_cover _ _ hb
  have h:=of_decide_eq_true ((List.all_eq_true.mp (sources_checked c j)) g hmem)
  obtain ⟨hid,hup⟩:=h
  refine ⟨owner g,?_,?_⟩
  · simpa only [hid] using hup
  · intro t
    rcases targets_checked g (activeRay d t) with hz | good
    · have hz':=congrArg (fun n:ℕ=>n.testBit d.val) hz
      simp [Nat.testBit_and,hd,incident_checked] at hz'
    · simpa only [hid] using good
theorem sandwiches:rows.Sandwiches:=by
  apply rows.sandwiches_of_active
  intro c i hi d
  obtain ⟨j,rfl⟩:=mem_raySet.mp hi
  obtain ⟨k,hlo,hhi⟩:=integral_sandwich c j d
  refine ⟨k,?_,?_⟩
  · intro b hb
    obtain ⟨t,rfl⟩:=mem_raySet.mp hb
    have h:=hlo t
    change (if activeRay c t=activeRay c j then (1:ℚ) else 0) ≤
      (dot (extRow4 k (activeRay c j)) (ray (activeRay c t)):ℚ) / 4
    apply (le_div_iff₀ (by norm_num:(0:ℚ) < 4)).mpr
    unfold low4 at h
    split_ifs at h ⊢ <;> norm_num <;> exact_mod_cast h
  · intro b hb
    obtain ⟨t,rfl⟩:=mem_raySet.mp hb
    have h:=hhi t
    change (dot (extRow4 k (activeRay c j)) (ray (activeRay d t)):ℚ) / 4 ≤
      (if activeRay d t=activeRay c j then (1:ℚ) else 0)
    apply (div_le_iff₀ (by norm_num:(0:ℚ) < 4)).mpr
    unfold low4 at h
    split_ifs at h ⊢ <;> norm_num <;> exact_mod_cast h
end OpenMath.A299896.BarData
namespace OpenMath.A299896.BarData
def fan:RationalFan (Fin 66) (Fin 128) Vec:=rows.toFan expands sandwiches
theorem model:ChartModel fan where
  ray_eq _:=rfl
  inj:=activeRay_injective
  chosen p:=(hasPoint_iff _ _).mpr (chart_covers p)
  on_row c p hp j:=by
    rw [fan.coord_eq_row (c:=c) (rows_nonneg hp)]
    change (dot (extRow4 c (activeRay c j)) p:ℚ) / 4=_
    rw [ext_on]
  off_row c p hp i hi:=by
    rw [fan.coord_eq_row (c:=c) (rows_nonneg hp)]
    change (dot (extRow4 c i) p:ℚ) / 4=0
    simp [ext_off c i hi,dot]
theorem fold_eq_of_hasPoint {c:Fin 128} {p:Vec} (hc:hasPoint c p=true) :
    fold p=foldIn c p:=model.fold_eq_foldIn hc
end OpenMath.A299896.BarData
namespace OpenMath.A299896.BarTable
open BarData
abbrev Neighbor:=Fin 48 × Vec
def moves:Array (Neighbor × Neighbor × Neighbor × Neighbor):=
  #[
    ((1,0,0,0),(2,0,0,0),(3,0,0,0),(4,0,0,0)),
    ((0,0,0,0),(2,0,0,0),(5,0,0,0),(6,0,0,0)),
    ((0,0,0,0),(1,0,0,0),(7,0,0,0),(8,0,0,0)),
    ((0,0,0,0),(9,0,0,0),(10,0,0,0),(11,0,0,0)),
    ((0,0,0,0),(6,0,0,0),(8,0,0,0),(12,0,0,0)),
    ((1,0,0,0),(13,0,0,0),(14,0,0,0),(15,0,0,0)),
    ((1,0,0,0),(4,0,0,0),(8,0,0,0),(16,0,0,0)),
    ((2,0,0,0),(17,0,0,0),(18,0,0,0),(19,0,0,0)),
    ((2,0,0,0),(4,0,0,0),(6,0,0,0),(20,0,0,0)),
    ((3,0,0,0),(10,0,0,0),(21,0,0,0),(22,0,0,0)),
    ((3,0,0,0),(9,0,0,0),(23,0,0,0),(24,0,0,0)),
    ((3,0,0,0),(22,0,0,0),(24,0,0,0),(25,0,0,0)),
    ((4,0,0,0),(26,0,0,0),(27,0,0,0),(28,0,0,0)),
    ((5,0,0,0),(29,0,0,0),(30,0,0,0),(31,0,0,0)),
    ((5,0,0,0),(15,0,0,0),(29,0,0,0),(32,0,0,0)),
    ((5,0,0,0),(14,0,0,0),(30,0,0,0),(33,0,0,0)),
    ((6,0,0,0),(34,0,0,0),(35,0,0,0),(36,0,0,0)),
    ((7,0,0,0),(18,0,0,0),(37,0,0,0),(38,0,0,0)),
    ((7,0,0,0),(17,0,0,0),(39,0,0,0),(40,0,0,0)),
    ((7,0,0,0),(38,0,0,0),(40,0,0,0),(41,0,0,0)),
    ((8,0,0,0),(42,0,0,0),(43,0,0,0),(44,0,0,0)),
    ((9,0,0,0),(32,0,0,0),(43,1,0,0),(44,1,0,0)),
    ((9,0,0,0),(11,0,0,0),(24,0,0,0),(38,0,1,0)),
    ((10,0,0,0),(34,0,0,1),(35,0,0,1),(39,0,0,0)),
    ((10,0,0,0),(11,0,0,0),(22,0,0,0),(30,-1,1,1)),
    ((11,0,0,0),(31,-1,1,1),(41,0,1,0),(45,0,0,0)),
    ((12,0,0,0),(27,0,0,0),(33,-1,1,0),(35,0,0,0)),
    ((12,0,0,0),(26,0,0,0),(37,-1,1,0),(43,0,0,0)),
    ((12,0,0,0),(33,-1,1,0),(37,-1,1,0),(45,0,0,0)),
    ((13,0,0,0),(14,0,0,0),(30,0,0,0),(40,1,0,-1)),
    ((13,0,0,0),(15,0,0,0),(24,1,-1,-1),(29,0,0,0)),
    ((13,0,0,0),(25,1,-1,-1),(41,1,0,-1),(46,0,0,0)),
    ((14,0,0,0),(21,0,0,0),(42,1,0,0),(44,1,0,0)),
    ((15,0,0,0),(26,1,-1,0),(28,1,-1,0),(37,0,0,0)),
    ((16,0,0,0),(23,0,0,-1),(39,0,0,-1),(46,0,0,0)),
    ((16,0,0,0),(23,0,0,-1),(26,0,0,0),(36,0,0,0)),
    ((16,0,0,0),(35,0,0,0),(39,0,0,-1),(42,0,0,0)),
    ((17,0,0,0),(27,1,-1,0),(28,1,-1,0),(33,0,0,0)),
    ((17,0,0,0),(19,0,0,0),(22,0,-1,0),(40,0,0,0)),
    ((18,0,0,0),(23,0,0,0),(34,0,0,1),(36,0,0,1)),
    ((18,0,0,0),(19,0,0,0),(29,-1,0,1),(38,0,0,0)),
    ((19,0,0,0),(25,0,-1,0),(31,-1,0,1),(47,0,0,0)),
    ((20,0,0,0),(32,-1,0,0),(36,0,0,0),(43,0,0,0)),
    ((20,0,0,0),(21,-1,0,0),(27,0,0,0),(42,0,0,0)),
    ((20,0,0,0),(21,-1,0,0),(32,-1,0,0),(47,0,0,0)),
    ((25,0,0,0),(28,0,0,0),(46,-1,1,1),(47,0,1,0)),
    ((31,0,0,0),(34,0,0,0),(45,1,-1,-1),(47,1,0,-1)),
    ((41,0,0,0),(44,0,0,0),(45,0,-1,0),(46,-1,0,1))]
def localOK (p:Vec) (s:Fin 48):Bool:=
  let v:=distance p s
  if p=0 ∧ s=4 then v == 0 else
  let (a,b,c,d):=moves[s.val]!
  let cost:=fun e:Neighbor=>distance (p+e.2) e.1
  v == 1+min (min (cost a) (cost b)) (min (cost c) (cost d))
def cellOK (p:Vec):Bool:=(List.finRange 48).all (localOK p)
end OpenMath.A299896.BarTable
open OMA.S_oeis_a299896
namespace OpenMath.A299896.BarTable
open BarData
set_option maxRecDepth 10000 in
def directions (s:Fin 48):List Neighbor:=
  let (a,b,c,d):=moves[s.val]!
  [a,b,c,d]
set_option maxRecDepth 10000 in
private abbrev Triple:=ℕ × ℕ × Vec
set_option maxRecDepth 10000 in
private def reverse (e:Triple):Triple:=(e.2.1,e.1,-e.2.2)
set_option maxRecDepth 10000 in
private theorem reverse_twice (e:Triple):reverse (reverse e)=e:=by simp [reverse]
set_option maxRecDepth 10000 in
private theorem mem_reversed (l:List Triple) (e:Triple) :
    e ∈ l.map reverse ↔ reverse e ∈ l:=by
  rw [List.mem_map]
  constructor
  · rintro ⟨a,ha,rfl⟩; simpa [reverse_twice] using ha
  · intro h; exact ⟨reverse e,h,reverse_twice e⟩
set_option maxRecDepth 10000 in
private def packed:List Triple:=(List.finRange 48).flatMap fun s=>
  (directions s).map fun e=>(s.val+1,e.1.val+1,e.2)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem checked_directions:packed.toFinset =
    (edgeOrbits ++ edgeOrbits.map reverse).toFinset:=by decide +kernel
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
private theorem checked_nonloops:∀ s:Fin 48,∀ e ∈ directions s,e.1 ≠ s:=by decide +kernel
set_option maxRecDepth 10000 in
private theorem mem_packed (s t:Fin 48) (v:Vec) :
    (s.val+1,t.val+1,v) ∈ packed ↔ (t,v) ∈ directions s:=by
  simp only [packed,List.mem_flatMap,List.mem_finRange,true_and,List.mem_map,
    Prod.mk.injEq,Nat.add_right_cancel_iff]
  constructor
  · rintro ⟨s',⟨t',v'⟩,hm,h₁,h₂,rfl⟩
    have hs:s'=s:=Fin.ext h₁
    have ht:t'=t:=Fin.ext h₂
    simpa [hs,ht] using hm
  · intro h
    exact ⟨s,(t,v),h,rfl,rfl,rfl⟩
set_option maxRecDepth 10000 in
theorem adj_iff_direction (x y:Vertex):bar.Adj x y ↔ (y.1,y.2 - x.2) ∈ directions x.1:=by
  rw [← mem_packed]
  rw [← List.mem_toFinset,checked_directions]
  simp only [List.mem_toFinset,List.mem_append,mem_reversed,reverse,neg_sub]
  change (x ≠ y ∧ _) ↔ _
  constructor
  · exact And.right
  · intro h
    refine ⟨?_,h⟩
    rintro rfl
    have hd:(x.1.val+1,x.1.val+1,x.2-x.2) ∈ packed.toFinset:=by
      rw [checked_directions]
      simpa only [List.mem_toFinset,List.mem_append,mem_reversed,reverse,neg_sub] using h
    exact checked_nonloops x.1 _ ((mem_packed _ _ _).mp (List.mem_toFinset.mp hd)) rfl
set_option maxRecDepth 10000 in
def target (p:Vec) (e:Neighbor):Vertex:=(e.1,p+e.2)
set_option maxRecDepth 10000 in
theorem adj_iff_target (x y:Vertex) :
    bar.Adj x y ↔ y ∈ (directions x.1).map (target x.2):=by
  rw [adj_iff_direction,List.mem_map]
  constructor
  · intro h
    refine ⟨(y.1,y.2-x.2),h,?_⟩
    apply Prod.ext
    · rfl
    · change x.2+(y.2 - x.2)=y.2
      abel
  · rintro ⟨⟨t,v⟩,h,rfl⟩
    simpa [target] using h
set_option maxRecDepth 10000 in
def edgeShifts:List Vec:=
  [(-1,0,0),(-1,0,1),(-1,1,0),(-1,1,1),(0,-1,0),(0,0,-1),(0,0,0),
   (0,0,1),(0,1,0),(1,-1,-1),(1,-1,0),(1,0,-1),(1,0,0)]
set_option maxRecDepth 10000 in
private theorem shifts_checked:∀ s:Fin 48,∀ e ∈ directions s,e.2 ∈ edgeShifts:=by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem gradient_table:∀ (c:Fin 128) (j:Fin 3),∀ e ∈ edgeShifts,
    dot (row4 c j) e ≤ 4*(variation (activeRay c j):ℤ):=by decide +kernel
set_option maxRecDepth 10000 in
theorem edge_displacement {x y:Vertex} (h:bar.Adj x y):x.2 - y.2 ∈ edgeShifts:=
  shifts_checked y.1 _ ((adj_iff_direction y x).mp h.symm)
end OpenMath.A299896.BarTable
namespace OpenMath.A299896
variable {V:Type*} {G:SimpleGraph V} {root:V} {D:V → ℕ}
private theorem le_walk_length_add (edge:∀ {u v},G.Adj u v → D u ≤ D v+1)
    {x y:V} (p:G.Walk x y):D x ≤ p.length+D y:=by
  induction p with
  | nil=>simp
  | cons h p ih=>
    have h':=edge h
    simp only [SimpleGraph.Walk.length_cons]
    omega
theorem exists_walk_to_root_of_descent (zero:D root=0)
    (predecessor:∀ x,x ≠ root → ∃ y,G.Adj x y ∧ D x=D y+1) (x:V) :
    ∃ p:G.Walk x root,p.length=D x:=by
  suffices descend:∀ n x,D x=n → ∃ p:G.Walk x root,p.length=n by
    exact descend (D x) x rfl
  intro n
  induction n with
  | zero=>
    intro x hx
    by_cases h:x=root
    · subst x
      exact ⟨.nil,rfl⟩
    · obtain ⟨y,_,hy⟩:=predecessor x h
      omega
  | succ n ih=>
    intro x hx
    have h:x ≠ root:=fun he=>by subst x; omega
    obtain ⟨y,hxy,hy⟩:=predecessor x h
    obtain ⟨p,hp⟩:=ih y (by omega)
    exact ⟨.cons hxy p,by simp [hp]⟩
theorem edist_eq_of_bellman (zero:D root=0)
    (edge:∀ {u v},G.Adj u v → D u ≤ D v+1)
    (predecessor:∀ x,x ≠ root → ∃ y,G.Adj x y ∧ D x=D y+1) (x:V) :
    G.edist root x=D x:=by
  obtain ⟨p,hp⟩:=exists_walk_to_root_of_descent zero predecessor x
  have reachable:G.Reachable x root:=⟨p⟩
  obtain ⟨q,hq⟩:=reachable.exists_walk_length_eq_dist
  have upper:=SimpleGraph.dist_le p
  have lower:=le_walk_length_add edge q
  have exactDistance:G.dist x root=D x:=by omega
  rw [SimpleGraph.edist_comm,← reachable.coe_dist_eq_edist,exactDistance]
theorem dist_eq_of_bellman (zero:D root=0)
    (edge:∀ {u v},G.Adj u v → D u ≤ D v+1)
    (predecessor:∀ x,x ≠ root → ∃ y,G.Adj x y ∧ D x=D y+1) (x:V) :
    G.dist root x=D x:=by
  simp [SimpleGraph.dist,edist_eq_of_bellman zero edge predecessor x]
def BellmanAt (G:SimpleGraph V) (root:V) (D:V → ℕ) (x:V):Prop:=
  (∀ y,G.Adj x y → D x ≤ D y+1) ∧
    (x ≠ root → ∃ y,G.Adj x y ∧ D x=D y+1)
theorem edist_eq_of_bellman_core (core:V → Prop) (rank:V → ℕ)
    (zero:D root=0) (checked:∀ x,core x → BellmanAt G root D x)
    (reduce:∀ x,¬ core x → ∃ (shift:V ≃ V) (k:ℕ),
      rank (shift x) < rank x ∧ shift x ≠ root ∧
      D x=D (shift x)+k ∧
      (∀ y,G.Adj x y ↔ G.Adj (shift x) (shift y)) ∧
      (∀ y,G.Adj x y → D y=D (shift y)+k)) (x:V) :
    G.edist root x=D x:=by
  have every:∀ v,BellmanAt G root D v:=by
    intro v
    induction v using (measure rank).wf.induction with
    | h v ih=>
      by_cases hcore:core v
      · exact checked v hcore
      obtain ⟨shift,k,hlt,hnr,hv,hadj,hcost⟩:=reduce v hcore
      obtain ⟨hedge,hdown⟩:=ih (shift v) hlt
      constructor
      · intro w hw
        have h1:=hedge (shift w) ((hadj w).mp hw)
        have h2:=hcost w hw
        omega
      · intro _
        obtain ⟨w,hw,heq⟩:=hdown hnr
        have he:G.Adj v (shift.symm w):=(hadj _).mpr (by simpa using hw)
        refine ⟨shift.symm w,he,?_⟩
        have hc:=hcost _ he
        rw [shift.apply_symm_apply] at hc
        omega
  exact edist_eq_of_bellman zero (fun {u v} h=>(every u).1 v h)
    (fun v=>(every v).2) x
end OpenMath.A299896
open OMA.S_oeis_a299896
namespace OpenMath.A299896.BarTable
open BarData
set_option maxRecDepth 10000 in
def vertexValue (x:Vertex):ℕ:=distance x.2 x.1
set_option maxRecDepth 10000 in
private theorem zero_of_local {x:Vertex} (he:x=origin)
    (h:localOK x.2 x.1=true):vertexValue x=0:=by
  subst x
  simpa [localOK,vertexValue,origin] using h
set_option maxRecDepth 10000 in
theorem bellmanAt_of_localOK (x:Vertex) (h:localOK x.2 x.1=true) :
    BellmanAt bar origin vertexValue x:=by
  by_cases hr:x=origin
  · have hz:=zero_of_local hr h
    exact ⟨fun _ _=>hz.le.trans (Nat.zero_le _),fun hn=>(hn hr).elim⟩
  have hnr:¬ (x.2=0 ∧ x.1=4):=by
    rintro ⟨h₁,h₂⟩; exact hr (Prod.ext h₂ h₁)
  generalize ht:moves[x.1.val]! =quad
  obtain ⟨a,b,c,d⟩:=quad
  have hd:directions x.1=[a,b,c,d]:=by simp [directions,ht]
  let f (e:Neighbor):=vertexValue (target x.2 e)
  have hh:vertexValue x=1+min (min (f a) (f b)) (min (f c) (f d)):=by
    simpa only [localOK,if_neg hnr,ht,beq_iff_eq,vertexValue,f,target] using h
  have he (e:Neighbor) (hm:e ∈ [a,b,c,d]):bar.Adj x (target x.2 e):=by
    apply (adj_iff_target _ _).mpr
    exact List.mem_map.mpr ⟨e,hd ▸ hm,rfl⟩
  constructor
  · intro y hy
    obtain ⟨e,hm,rfl⟩:=List.mem_map.mp ((adj_iff_target _ _).mp hy)
    rw [hd] at hm
    change vertexValue x ≤ f e+1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl <;> omega
  · intro _
    have hx:vertexValue x=f a+1 ∨ vertexValue x=f b+1 ∨
        vertexValue x=f c+1 ∨ vertexValue x=f d+1:=by omega
    rcases hx with ha | hb | hc | hd'
    · exact ⟨_,he a (by simp),ha⟩
    · exact ⟨_,he b (by simp),hb⟩
    · exact ⟨_,he c (by simp),hc⟩
    · exact ⟨_,he d (by simp),hd'⟩
set_option maxRecDepth 10000 in
theorem edist_eq_distance_of_coreAt
    (F:RationalFan (Fin 66) (Fin 128) Vec) (M:ChartModel F) (L:ℕ) (hL:2 ≤ L)
    (variation_bound:∀ x y:Vertex,bar.Adj x y → ∀ i,
      F.coord x.2 i - F.coord y.2 i ≤ variation i)
    (checked:∀ p,F.coreAt L (fun i=>variation i) p → cellOK p=true) (x:Vertex) :
    bar.edist origin x=distance x.2 x.1:=by
  have local_of_checked (y:Vertex) (hy:F.coreAt L (fun i=>variation i) y.2) :
      localOK y.2 y.1=true:=by
    have hh:=checked y.2 hy
    have all:=List.all_eq_true.mp hh
    exact all _ (List.mem_finRange y.1)
  have root_core:F.coreAt L (fun i=>variation i) origin.2:=by
    intro i
    change F.coord 0 i ≤ (L:ℚ)+(variation i:ℕ)
    rw [F.coord_zero]
    positivity
  change bar.edist origin x=vertexValue x
  refine edist_eq_of_bellman_core (fun y:Vertex=>F.coreAt L (fun i=>variation i) y.2)
    (fun y=>F.rank y.2) (zero_of_local rfl (local_of_checked _ root_core))
    (fun y hy=>bellmanAt_of_localOK y (local_of_checked y hy)) ?_ x
  intro y hy
  have reduce:=F.reduce_outside_coreAt bar (4:Fin 48) 2 L hL (by omega) (fun i=>(variation i:ℚ))
    (fun i=>Nat.cast_nonneg _) length (fun t q=>anchorDist q t)
    (fun a b v=>RationalFan.periodic_fromRel
      (fun (s t:Fin 48) w=>(s.val+1,t.val+1,w) ∈ edgeOrbits) a b v) variation_bound y hy
  have origin_pair:origin=((4:Fin 48),(0:Vec)):=by decide +kernel
  simpa only [vertexValue,M.value_eq_distance,origin_pair] using reduce
set_option maxRecDepth 10000 in
theorem edist_eq_distance_of_core
    (F:RationalFan (Fin 66) (Fin 128) Vec) (M:ChartModel F)
    (variation_bound:∀ x y:Vertex,bar.Adj x y → ∀ i,
      F.coord x.2 i - F.coord y.2 i ≤ variation i)
    (checked:∀ p,(fold p).2.2=true → cellOK p=true) (x:Vertex) :
    bar.edist origin x=distance x.2 x.1:=by
  apply edist_eq_distance_of_coreAt F M 3 (by decide) variation_bound _ x
  intro p hp
  apply checked p
  apply (M.core_iff_fold p).mp
  simpa only [RationalFan.coreAt,RationalFan.core,Nat.cast_ofNat,
    show (2:ℚ)+1=3 by norm_num] using hp
set_option maxRecDepth 10000 in
theorem edge_coordinate_drop (x y:Vertex) (h:bar.Adj x y) (i:Fin 66) :
    fan.coord x.2 i - fan.coord y.2 i ≤ variation i:=by
  apply rows.edge_drop_le expands sandwiches
  intro c
  change (dot (extRow4 c i) (x.2-y.2):ℚ)/4 ≤ (variation i:ℚ)
  by_cases hi:∃ j,activeRay c j=i
  · obtain ⟨j,rfl⟩:=hi
    rw [ext_on,div_le_iff₀ (by norm_num:(0:ℚ) < 4),mul_comm]
    exact_mod_cast gradient_table c j _ (edge_displacement h)
  · push Not at hi
    simp [ext_off c i hi,dot]
set_option maxRecDepth 10000 in
theorem edist_eq_distance
    (checked:∀ p,(fold p).2.2=true → cellOK p=true) (x:Vertex) :
    bar.edist origin x=distance x.2 x.1:=
  edist_eq_distance_of_core fan model edge_coordinate_drop checked x
end OpenMath.A299896.BarTable
namespace OpenMath.A299896.Quick
open BarData FastBarTable
def locate (p:Vec):Fin 128:=
  (if 0 ≤ dot (-1,0,0) p then (if 0 ≤ dot (0,-1,1) p then (if 0 ≤ dot (0,-1,0) p then (if 0 ≤ dot (-1,0,-1) p then (if 0 ≤ dot (0,0,-1) p then (if 0 ≤ dot (-1,1,1) p then 70 else (if 0 ≤ dot (-1,-1,3) p then (if 0 ≤ dot (-1,1,-3) p then 47 else 78) else 46)) else (if 0 ≤ dot (-1,1,0) p then (if 0 ≤ dot (-1,-1,-2) p then (if 0 ≤ dot (-1,1,-2) p then 71 else 94) else 95) else 93)) else (if 0 ≤ dot (-1,-1,-1) p then (if 0 ≤ dot (0,-1,-1) p then (if 0 ≤ dot (-2,-1,-3) p then 35 else 119) else (if 0 ≤ dot (-2,1,-1) p then 108 else 118)) else (if 0 ≤ dot (-2,-1,-1) p then (if 0 ≤ dot (-2,1,-1) p then 36 else 115) else (if 0 ≤ dot (-2,-3,-1) p then 114 else 92)))) else (if 0 ≤ dot (-1,0,-1) p then (if 0 ≤ dot (-1,-1,-1) p then (if 0 ≤ dot (-1,-4,0) p then (if 0 ≤ dot (-1,-2,-2) p then 101 else (if 0 ≤ dot (-1,2,-2) p then 99 else 73)) else 100) else (if 0 ≤ dot (-1,2,-2) p then (if 0 ≤ dot (-3,-2,-2) p then (if 0 ≤ dot (-3,0,-4) p then 41 else 42) else 45) else 72)) else (if 0 ≤ dot (-1,-1,0) p then (if 0 ≤ dot (-2,0,-1) p then (if 0 ≤ dot (0,-2,1) p then (if 0 ≤ dot (-2,-2,-1) p then 91 else 110) else 111) else 109) else (if 0 ≤ dot (-3,-1,-1) p then 120 else (if 0 ≤ dot (-1,-3,1) p then 37 else (if 0 ≤ dot (-3,-3,1) p then 124 else 125)))))) else (if 0 ≤ dot (0,0,-1) p then (if 0 ≤ dot (-1,-1,0) p then (if 0 ≤ dot (0,-1,0) p then (if 0 ≤ dot (-1,1,1) p then 69 else (if 0 ≤ dot (-1,-3,1) p then (if 0 ≤ dot (-1,3,-1) p then 51 else 50) else 8)) else (if 0 ≤ dot (-1,0,1) p then (if 0 ≤ dot (-1,-2,-1) p then (if 0 ≤ dot (-1,-2,1) p then 26 else 1) else 66) else 2)) else (if 0 ≤ dot (-1,-1,-1) p then (if 0 ≤ dot (0,-1,-1) p then (if 0 ≤ dot (-2,-3,-1) p then 62 else 84) else (if 0 ≤ dot (-2,-1,1) p then 23 else 83)) else (if 0 ≤ dot (-2,-1,-1) p then (if 0 ≤ dot (-2,-1,1) p then 68 else 86) else (if 0 ≤ dot (-2,-1,-3) p then 85 else 25)))) else (if 0 ≤ dot (-1,-1,0) p then (if 0 ≤ dot (-1,-1,-1) p then (if 0 ≤ dot (-1,-2,-2) p then 98 else (if 0 ≤ dot (-1,-2,2) p then (if 0 ≤ dot (-1,0,-4) p then 97 else 96) else 65)) else (if 0 ≤ dot (-1,-2,2) p then (if 0 ≤ dot (-3,-4,0) p then 43 else (if 0 ≤ dot (-3,-2,-2) p then 44 else 6)) else 22)) else (if 0 ≤ dot (-1,0,-1) p then (if 0 ≤ dot (-2,-1,0) p then (if 0 ≤ dot (0,-1,2) p then 74 else (if 0 ≤ dot (-2,-1,-2) p then 67 else 30)) else 31) else (if 0 ≤ dot (-3,-1,-1) p then 123 else (if 0 ≤ dot (-1,1,-3) p then 32 else (if 0 ≤ dot (-3,1,-3) p then 122 else 121))))))) else (if 0 ≤ dot (0,-1,1) p then (if 0 ≤ dot (0,0,-1) p then (if 0 ≤ dot (-1,-1,0) p then (if 0 ≤ dot (-1,0,-1) p then (if 0 ≤ dot (-3,-1,-1) p then (if 0 ≤ dot (-1,1,-3) p then (if 0 ≤ dot (-3,1,-3) p then 39 else 40) else 76) else 4) else (if 0 ≤ dot (-2,-1,0) p then 75 else (if 0 ≤ dot (0,-1,2) p then (if 0 ≤ dot (-2,-1,-2) p then 57 else 16) else 0))) else (if 0 ≤ dot (-1,-1,-1) p then (if 0 ≤ dot (-1,-2,2) p then 14 else (if 0 ≤ dot (-3,-4,0) p then (if 0 ≤ dot (-3,-2,-2) p then 3 else 53) else 52)) else (if 0 ≤ dot (-1,-2,-2) p then (if 0 ≤ dot (-1,-2,2) p then 56 else (if 0 ≤ dot (-1,0,-4) p then 55 else 54)) else 17))) else (if 0 ≤ dot (-1,-1,0) p then (if 0 ≤ dot (-1,-1,-1) p then (if 0 ≤ dot (-2,-1,-1) p then (if 0 ≤ dot (-2,-1,-3) p then 77 else 116) else (if 0 ≤ dot (-2,-1,1) p then 117 else 15)) else (if 0 ≤ dot (0,-1,-1) p then (if 0 ≤ dot (-2,-1,1) p then 112 else 12) else (if 0 ≤ dot (-2,-3,-1) p then 113 else 29))) else (if 0 ≤ dot (0,-1,0) p then (if 0 ≤ dot (-1,0,1) p then 10 else (if 0 ≤ dot (-1,-2,-1) p then 13 else (if 0 ≤ dot (-1,-2,1) p then 11 else 58))) else (if 0 ≤ dot (-1,1,1) p then (if 0 ≤ dot (-1,-3,1) p then 38 else (if 0 ≤ dot (-1,3,-1) p then 127 else 126)) else 59)))) else (if 0 ≤ dot (0,-1,0) p then (if 0 ≤ dot (-1,0,-1) p then (if 0 ≤ dot (-1,-1,0) p then (if 0 ≤ dot (-3,-1,-1) p then (if 0 ≤ dot (-1,-3,1) p then (if 0 ≤ dot (-3,-3,1) p then 48 else 49) else 7) else 5) else (if 0 ≤ dot (-2,0,-1) p then 9 else (if 0 ≤ dot (0,-2,1) p then 60 else (if 0 ≤ dot (-2,-2,-1) p then 19 else 21)))) else (if 0 ≤ dot (-1,-1,-1) p then (if 0 ≤ dot (-1,2,-2) p then 107 else (if 0 ≤ dot (-3,-2,-2) p then 61 else (if 0 ≤ dot (-3,0,-4) p then 106 else 105))) else (if 0 ≤ dot (-1,-4,0) p then 102 else (if 0 ≤ dot (-1,-2,-2) p then (if 0 ≤ dot (-1,2,-2) p then 104 else 103) else 79)))) else (if 0 ≤ dot (-1,0,-1) p then (if 0 ≤ dot (-1,-1,-1) p then (if 0 ≤ dot (-2,1,-1) p then (if 0 ≤ dot (0,-3,-1) p then (if 0 ≤ dot (-2,-3,-1) p then 20 else 90) else 89) else 34) else (if 0 ≤ dot (-2,1,-1) p then (if 0 ≤ dot (-2,-1,-3) p then (if 0 ≤ dot (-4,-1,-3) p then 87 else 88) else 27) else 33)) else (if 0 ≤ dot (0,0,-1) p then (if 0 ≤ dot (-1,1,0) p then 28 else (if 0 ≤ dot (-1,-1,-2) p then 82 else (if 0 ≤ dot (-1,1,-2) p then 81 else 80))) else (if 0 ≤ dot (-1,1,-1) p then (if 0 ≤ dot (-1,1,-3) p then 24 else 63) else (if 0 ≤ dot (-1,1,1) p then 64 else 18)))))))
structure Axis where
  normal:Vec
  ray:Vec
  len:ℕ
  bound:ℕ
  deriving DecidableEq,Inhabited
abbrev Model:=Axis × Axis × Axis
private def model0 (n:ℕ):Model:=
  match n%8 with
  | 0=>(⟨(0,4,-8),(1,-1,-1),8,6⟩,⟨(4,0,4),(2,-2,-1),14,5⟩,⟨(-4,-4,0),(1,-2,-1),14,5⟩)
  | 1=>(⟨(-2,-4,-2),(-1,0,-1),14,5⟩,⟨(-2,0,2),(-2,1,0),14,5⟩,⟨(2,4,-2),(-1,1,-1),14,4⟩)
  | 2=>(⟨(-4,-4,0),(-1,0,-1),14,5⟩,⟨(0,4,0),(-1,1,-1),14,4⟩,⟨(4,0,-4),(0,0,-1),8,6⟩)
  | 3=>(⟨(4,4,0),(4,-3,-3),26,4⟩,⟨(0,-4,4),(2,-2,-1),14,5⟩,⟨(-12,-8,-8),(1,-1,-1),8,6⟩)
  | 4=>(⟨(-4,0,-4),(2,-3,-3),26,4⟩,⟨(12,4,4),(1,-1,-1),8,6⟩,⟨(0,-4,4),(1,-2,-1),14,5⟩)
  | 5=>(⟨(-4,-4,0),(2,-3,-3),26,4⟩,⟨(0,4,-4),(1,-1,-2),14,5⟩,⟨(12,4,4),(1,-1,-1),8,6⟩)
  | 6=>(⟨(-4,-4,0),(-4,3,3),26,4⟩,⟨(12,8,8),(-1,1,1),8,6⟩,⟨(0,4,-4),(-2,2,1),14,5⟩)
  | _=>(⟨(-4,-4,0),(0,-1,-3),26,4⟩,⟨(4,12,-4),(0,0,-1),8,6⟩,⟨(4,0,0),(1,-1,-2),14,5⟩)
private def model1 (n:ℕ):Model:=
  match n%8 with
  | 0=>(⟨(0,-4,0),(0,-1,-3),26,4⟩,⟨(-4,0,0),(-1,0,-1),14,5⟩,⟨(4,12,-4),(0,0,-1),8,6⟩)
  | 1=>(⟨(4,4,0),(1,0,-2),14,5⟩,⟨(0,-4,0),(1,-1,-2),14,5⟩,⟨(-8,0,-4),(0,0,-1),8,6⟩)
  | 2=>(⟨(0,-4,0),(1,-1,1),14,4⟩,⟨(4,4,0),(1,0,1),14,5⟩,⟨(-4,0,4),(0,0,1),8,6⟩)
  | 3=>(⟨(-2,-4,2),(1,-1,1),14,4⟩,⟨(2,0,-2),(2,-1,0),14,5⟩,⟨(2,4,2),(1,0,1),14,5⟩)
  | 4=>(⟨(4,4,4),(1,-1,1),14,4⟩,⟨(-4,-4,0),(2,-3,1),26,4⟩,⟨(8,4,-4),(1,-1,0),8,6⟩)
  | 5=>(⟨(0,0,4),(1,-1,1),14,4⟩,⟨(-4,-8,-4),(1,-1,0),8,6⟩,⟨(4,4,0),(2,-1,0),14,5⟩)
  | 6=>(⟨(4,4,0),(4,-3,-1),26,4⟩,⟨(-4,-8,8),(1,-1,0),8,6⟩,⟨(-4,-4,-4),(2,-2,-1),14,5⟩)
  | _=>(⟨(-4,-4,-4),(1,-2,0),14,4⟩,⟨(8,4,-4),(1,-1,0),8,6⟩,⟨(0,0,4),(2,-3,1),26,4⟩)
private def model2 (n:ℕ):Model:=
  match n%8 with
  | 0=>(⟨(-4,-4,0),(1,-2,0),14,4⟩,⟨(0,0,-4),(2,-2,-1),14,5⟩,⟨(8,4,8),(1,-1,0),8,6⟩)
  | 1=>(⟨(4,8,8),(1,0,0),8,6⟩,⟨(0,-4,4),(2,-1,0),14,5⟩,⟨(0,0,-4),(4,-1,-1),26,4⟩)
  | 2=>(⟨(0,4,-4),(1,1,0),14,4⟩,⟨(0,0,4),(2,1,1),26,4⟩,⟨(4,-4,-4),(1,0,0),8,6⟩)
  | 3=>(⟨(4,0,2),(2,-1,-2),14,5⟩,⟨(-4,-4,-2),(1,-1,-2),14,5⟩,⟨(0,4,-2),(1,0,-2),14,5⟩)
  | 4=>(⟨(0,4,0),(0,1,-3),26,4⟩,⟨(4,0,0),(1,0,-2),14,5⟩,⟨(-8,-12,-4),(0,0,-1),8,6⟩)
  | 5=>(⟨(8,8,4),(1,0,-1),8,6⟩,⟨(0,-4,0),(2,-1,-2),14,5⟩,⟨(-4,0,-4),(1,0,-2),14,5⟩)
  | 6=>(⟨(4,8,-8),(-1,1,0),8,6⟩,⟨(-4,-4,0),(-4,3,1),26,4⟩,⟨(4,4,4),(-2,2,1),14,5⟩)
  | _=>(⟨(4,4,0),(-2,3,-1),26,4⟩,⟨(-4,-4,-4),(-1,1,-1),14,4⟩,⟨(-8,-4,4),(-1,1,0),8,6⟩)
private def model3 (n:ℕ):Model:=
  match n%8 with
  | 0=>(⟨(-4,4,-12),(0,1,0),8,6⟩,⟨(0,0,4),(0,3,1),26,4⟩,⟨(4,0,0),(1,1,0),14,4⟩)
  | 1=>(⟨(8,4,12),(0,1,0),8,6⟩,⟨(0,0,-4),(0,3,-1),26,4⟩,⟨(-4,0,0),(-1,2,0),14,4⟩)
  | 2=>(⟨(-4,-8,4),(-1,0,0),8,6⟩,⟨(0,4,0),(-2,1,0),14,5⟩,⟨(0,0,-4),(-1,0,-1),14,5⟩)
  | 3=>(⟨(4,0,0),(1,1,-1),14,5⟩,⟨(-4,0,-4),(0,3,-1),26,4⟩,⟨(8,4,12),(0,1,0),8,6⟩)
  | 4=>(⟨(0,0,-4),(1,1,-1),14,5⟩,⟨(-4,4,0),(0,1,0),8,6⟩,⟨(4,0,4),(1,1,0),14,4⟩)
  | 5=>(⟨(-4,-4,0),(0,-1,3),26,4⟩,⟨(4,0,0),(1,-1,1),14,4⟩,⟨(8,12,4),(0,0,1),8,6⟩)
  | 6=>(⟨(4,2,4),(-1,2,1),14,5⟩,⟨(0,2,-4),(-1,2,0),14,4⟩,⟨(-4,-2,0),(-2,2,1),14,5⟩)
  | _=>(⟨(0,0,4),(-1,2,1),14,5⟩,⟨(8,4,0),(0,1,0),8,6⟩,⟨(-4,0,-4),(-1,2,0),14,4⟩)
private def model4 (n:ℕ):Model:=
  match n%8 with
  | 0=>(⟨(-4,0,0),(-1,2,1),14,5⟩,⟨(4,0,4),(0,3,1),26,4⟩,⟨(-4,4,-12),(0,1,0),8,6⟩)
  | 1=>(⟨(-4,0,-4),(2,1,-3),26,4⟩,⟨(4,4,4),(1,1,-1),14,5⟩,⟨(8,-4,4),(1,0,-1),8,6⟩)
  | 2=>(⟨(0,4,0),(2,1,-3),26,4⟩,⟨(8,-4,4),(1,0,-1),8,6⟩,⟨(-4,-4,-4),(1,0,-2),14,5⟩)
  | 3=>(⟨(-4,0,0),(-1,-1,1),14,4⟩,⟨(-8,-4,-12),(0,-1,0),8,6⟩,⟨(4,0,4),(0,-3,1),26,4⟩)
  | 4=>(⟨(0,-4,0),(-2,-1,3),26,4⟩,⟨(4,4,4),(-1,0,2),14,4⟩,⟨(-8,4,-4),(-1,0,1),8,6⟩)
  | 5=>(⟨(4,4,0),(0,1,3),26,4⟩,⟨(-4,0,0),(-1,1,2),14,5⟩,⟨(-4,-12,4),(0,0,1),8,6⟩)
  | 6=>(⟨(0,4,0),(0,1,3),26,4⟩,⟨(-4,-12,4),(0,0,1),8,6⟩,⟨(4,0,0),(1,0,1),14,5⟩)
  | _=>(⟨(2,0,0),(2,-3,-3),26,4⟩,⟨(0,-2,2),(0,-3,-1),26,4⟩,⟨(-6,2,-6),(0,-1,-1),12,5⟩)
private def model5 (n:ℕ):Model:=
  match n%8 with
  | 0=>(⟨(-1,1,-3),(2,-3,-3),26,4⟩,⟨(6,-2,6),(1,-2,-1),14,5⟩,⟨(-3,-1,-1),(0,-3,-1),26,4⟩)
  | 1=>(⟨(2,2,2),(-4,3,3),26,4⟩,⟨(-6,0,-8),(-2,1,1),12,5⟩,⟨(0,-2,2),(-4,1,3),26,4⟩)
  | 2=>(⟨(-1,2,-2),(-4,3,3),26,4⟩,⟨(-3,-2,-2),(-4,1,3),26,4⟩,⟨(6,0,8),(-2,1,2),14,5⟩)
  | 3=>(⟨(2,2,2),(-4,3,3),26,4⟩,⟨(0,2,-2),(-4,3,1),26,4⟩,⟨(-6,-8,0),(-2,1,1),12,5⟩)
  | 4=>(⟨(-1,-2,2),(-4,3,3),26,4⟩,⟨(6,8,0),(-2,2,1),14,5⟩,⟨(-3,-2,-2),(-4,3,1),26,4⟩)
  | 5=>(⟨(-4,0,-4),(-4,3,3),26,4⟩,⟨(0,-4,4),(-2,1,2),14,5⟩,⟨(12,8,8),(-1,1,1),8,6⟩)
  | 6=>(⟨(-2,0,0),(-2,-1,-1),26,4⟩,⟨(2,2,-6),(0,-1,-1),12,5⟩,⟨(0,-2,2),(0,-3,-1),26,4⟩)
  | _=>(⟨(-1,1,-3),(-2,-1,-1),26,4⟩,⟨(1,-1,-1),(0,-3,-1),26,4⟩,⟨(-2,-2,6),(-1,-1,0),14,5⟩)
private def model6 (n:ℕ):Model:=
  match n%8 with
  | 0=>(⟨(0,2,-2),(0,-1,-3),26,4⟩,⟨(2,0,0),(2,-3,-3),26,4⟩,⟨(-6,-6,2),(0,-1,-1),12,5⟩)
  | 1=>(⟨(-3,-1,-1),(0,-1,-3),26,4⟩,⟨(6,6,-2),(1,-1,-2),14,5⟩,⟨(-1,-3,1),(2,-3,-3),26,4⟩)
  | 2=>(⟨(0,2,-2),(0,-1,-3),26,4⟩,⟨(2,-6,2),(0,-1,-1),12,5⟩,⟨(-2,0,0),(-2,-1,-1),26,4⟩)
  | 3=>(⟨(1,-1,-1),(0,-1,-3),26,4⟩,⟨(-1,-3,1),(-2,-1,-1),26,4⟩,⟨(-2,6,-2),(-1,0,-1),14,5⟩)
  | 4=>(⟨(0,-2,2),(4,-3,-1),26,4⟩,⟨(-2,-2,-2),(4,-3,-3),26,4⟩,⟨(6,8,0),(2,-1,-1),12,5⟩)
  | 5=>(⟨(3,2,2),(4,-3,-1),26,4⟩,⟨(-6,-8,0),(2,-2,-1),14,5⟩,⟨(1,2,-2),(4,-3,-3),26,4⟩)
  | 6=>(⟨(-1,-2,-2),(4,-3,-1),26,4⟩,⟨(1,2,-2),(4,-1,-1),26,4⟩,⟨(2,0,8),(2,-1,0),14,5⟩)
  | _=>(⟨(0,-2,2),(4,-3,-1),26,4⟩,⟨(-2,0,-8),(2,-1,-1),12,5⟩,⟨(2,2,2),(4,-1,-1),26,4⟩)
private def model7 (n:ℕ):Model:=
  match n%8 with
  | 0=>(⟨(0,0,-4),(4,-3,-1),26,4⟩,⟨(4,4,4),(2,-1,0),14,5⟩,⟨(-4,-8,8),(1,-1,0),8,6⟩)
  | 1=>(⟨(0,-2,4),(1,-2,0),14,4⟩,⟨(-4,-2,-4),(1,-2,-1),14,5⟩,⟨(4,2,0),(2,-2,-1),14,5⟩)
  | 2=>(⟨(4,8,-4),(1,0,0),8,6⟩,⟨(0,0,4),(1,0,1),14,5⟩,⟨(0,-4,0),(2,-1,0),14,5⟩)
  | 3=>(⟨(4,-4,-4),(1,0,0),8,6⟩,⟨(0,4,0),(2,1,1),26,4⟩,⟨(0,-4,4),(1,0,1),14,5⟩)
  | 4=>(⟨(4,4,0),(2,-1,-2),14,5⟩,⟨(0,-8,4),(1,-1,-1),8,6⟩,⟨(-4,0,-4),(1,-1,-2),14,5⟩)
  | 5=>(⟨(0,4,-4),(2,-1,-2),14,5⟩,⟨(4,0,4),(4,-3,-3),26,4⟩,⟨(-12,-8,-8),(1,-1,-1),8,6⟩)
  | 6=>(⟨(4,4,0),(0,1,-3),26,4⟩,⟨(-8,-12,-4),(0,0,-1),8,6⟩,⟨(-4,0,0),(-1,1,-1),14,4⟩)
  | _=>(⟨(2,-2,6),(0,1,1),12,5⟩,⟨(4,0,0),(1,1,0),14,4⟩,⟨(-2,2,-2),(0,3,1),26,4⟩)
private def model8 (n:ℕ):Model:=
  match n%8 with
  | 0=>(⟨(-2,2,2),(0,1,1),12,5⟩,⟨(2,-2,2),(2,1,1),26,4⟩,⟨(0,4,-4),(1,1,0),14,4⟩)
  | 1=>(⟨(4,8,-8),(-1,1,0),8,6⟩,⟨(-4,-4,-4),(-2,1,0),14,5⟩,⟨(0,0,4),(-4,3,1),26,4⟩)
  | 2=>(⟨(4,8,4),(-1,1,0),8,6⟩,⟨(0,0,-4),(-1,1,-1),14,4⟩,⟨(-4,-4,0),(-2,1,0),14,5⟩)
  | 3=>(⟨(4,4,0),(-1,2,0),14,4⟩,⟨(-8,-4,-8),(-1,1,0),8,6⟩,⟨(0,0,4),(-2,2,1),14,5⟩)
  | 4=>(⟨(4,4,4),(-1,2,0),14,4⟩,⟨(0,0,-4),(-2,3,-1),26,4⟩,⟨(-8,-4,4),(-1,1,0),8,6⟩)
  | 5=>(⟨(-4,4,4),(-1,0,0),8,6⟩,⟨(0,4,-4),(-1,0,-1),14,5⟩,⟨(0,-4,0),(-2,-1,-1),26,4⟩)
  | 6=>(⟨(-4,4,4),(-1,0,0),8,6⟩,⟨(0,0,-4),(-2,-1,-1),26,4⟩,⟨(0,-4,4),(-1,-1,0),14,5⟩)
  | _=>(⟨(-4,4,-8),(-1,0,0),8,6⟩,⟨(0,-4,0),(-1,-1,0),14,5⟩,⟨(0,0,4),(-2,0,1),14,5⟩)
private def model9 (n:ℕ):Model:=
  match n%8 with
  | 0=>(⟨(4,-8,8),(-1,0,1),8,6⟩,⟨(4,4,4),(-2,1,2),14,5⟩,⟨(-4,0,-4),(-4,1,3),26,4⟩)
  | 1=>(⟨(4,-8,8),(-1,0,1),8,6⟩,⟨(0,4,0),(-4,1,3),26,4⟩,⟨(-4,-4,-4),(-2,0,1),14,5⟩)
  | 2=>(⟨(4,4,0),(-1,2,1),14,5⟩,⟨(-4,0,-4),(-2,2,1),14,5⟩,⟨(0,-4,8),(-1,1,1),8,6⟩)
  | 3=>(⟨(-8,-4,0),(0,-1,0),8,6⟩,⟨(0,0,-4),(1,-2,-1),14,5⟩,⟨(4,0,4),(1,-2,0),14,4⟩)
  | 4=>(⟨(4,-4,12),(0,-1,0),8,6⟩,⟨(-4,0,-4),(0,-3,-1),26,4⟩,⟨(4,0,0),(1,-2,-1),14,5⟩)
  | 5=>(⟨(-8,-4,-12),(0,-1,0),8,6⟩,⟨(4,0,0),(1,-2,0),14,4⟩,⟨(0,0,4),(0,-3,1),26,4⟩)
  | 6=>(⟨(4,-4,12),(0,-1,0),8,6⟩,⟨(-4,0,0),(-1,-1,0),14,5⟩,⟨(0,0,-4),(0,-3,-1),26,4⟩)
  | _=>(⟨(0,4,-4),(2,0,-1),14,5⟩,⟨(4,8,8),(1,0,0),8,6⟩,⟨(0,-4,0),(4,-1,-1),26,4⟩)
private def model10 (n:ℕ):Model:=
  match n%8 with
  | 0=>(⟨(0,0,-4),(2,0,-1),14,5⟩,⟨(0,4,0),(1,1,0),14,4⟩,⟨(4,-4,8),(1,0,0),8,6⟩)
  | 1=>(⟨(2,-2,0),(2,0,-1),14,5⟩,⟨(-2,2,-4),(1,1,-1),14,5⟩,⟨(2,2,4),(1,1,0),14,4⟩)
  | 2=>(⟨(4,0,4),(2,0,-1),14,5⟩,⟨(-4,-4,-8),(1,0,-1),8,6⟩,⟨(0,4,0),(1,1,-1),14,5⟩)
  | 3=>(⟨(4,2,-2),(0,1,-1),12,5⟩,⟨(-4,-4,-4),(-1,1,-1),14,4⟩,⟨(0,2,2),(-2,3,-1),26,4⟩)
  | 4=>(⟨(4,6,2),(0,1,-1),12,5⟩,⟨(0,-2,-2),(0,1,-3),26,4⟩,⟨(-4,0,0),(-1,1,-1),14,4⟩)
  | 5=>(⟨(-4,-2,-6),(0,1,-1),12,5⟩,⟨(-4,0,0),(-1,2,0),14,4⟩,⟨(4,2,2),(0,3,-1),26,4⟩)
  | 6=>(⟨(4,2,-2),(0,1,-1),12,5⟩,⟨(-4,-2,-2),(-2,3,-1),26,4⟩,⟨(4,4,4),(-1,2,0),14,4⟩)
  | _=>(⟨(2,0,0),(2,1,-3),26,4⟩,⟨(-8,-2,-6),(0,1,-1),12,5⟩,⟨(2,2,2),(0,3,-1),26,4⟩)
private def model11 (n:ℕ):Model:=
  match n%8 with
  | 0=>(⟨(-2,-1,-3),(2,1,-3),26,4⟩,⟨(-2,1,-1),(0,3,-1),26,4⟩,⟨(8,2,6),(1,1,-1),14,5⟩)
  | 1=>(⟨(2,0,0),(2,1,-3),26,4⟩,⟨(-2,-2,-2),(0,1,-3),26,4⟩,⟨(0,6,2),(0,1,-1),12,5⟩)
  | 2=>(⟨(2,3,1),(2,1,-3),26,4⟩,⟨(0,-6,-2),(1,0,-2),14,5⟩,⟨(-2,1,-1),(0,1,-3),26,4⟩)
  | 3=>(⟨(4,0,4),(-1,0,2),14,4⟩,⟨(0,4,0),(-2,1,2),14,5⟩,⟨(-8,-8,-4),(-1,0,1),8,6⟩)
  | 4=>(⟨(-4,0,0),(-1,0,2),14,4⟩,⟨(0,-4,0),(0,-1,3),26,4⟩,⟨(8,12,4),(0,0,1),8,6⟩)
  | 5=>(⟨(0,0,4),(-1,-1,1),14,4⟩,⟨(-4,0,-4),(-1,-1,0),14,5⟩,⟨(4,-4,0),(0,-1,0),8,6⟩)
  | 6=>(⟨(2,-2,4),(-1,-1,1),14,4⟩,⟨(-2,2,0),(-2,0,1),14,5⟩,⟨(-2,-2,-4),(-1,-1,0),14,5⟩)
  | _=>(⟨(0,-4,0),(-1,-1,1),14,4⟩,⟨(4,4,8),(-1,0,1),8,6⟩,⟨(-4,0,-4),(-2,0,1),14,5⟩)
private def model12 (n:ℕ):Model:=
  match n%8 with
  | 0=>(⟨(-2,-2,-2),(-4,1,1),26,4⟩,⟨(2,0,8),(-2,1,1),12,5⟩,⟨(0,2,-2),(-4,3,1),26,4⟩)
  | 1=>(⟨(-1,-2,2),(-4,1,1),26,4⟩,⟨(1,2,2),(-4,3,1),26,4⟩,⟨(-2,0,-8),(-2,1,0),14,5⟩)
  | 2=>(⟨(0,0,4),(-4,1,1),26,4⟩,⟨(0,4,-4),(-2,1,0),14,5⟩,⟨(-4,-8,-8),(-1,0,0),8,6⟩)
  | 3=>(⟨(-1,2,-2),(-4,1,1),26,4⟩,⟨(-2,-8,0),(-2,0,1),14,5⟩,⟨(1,2,2),(-4,1,3),26,4⟩)
  | 4=>(⟨(-2,-2,-2),(-4,1,1),26,4⟩,⟨(0,-2,2),(-4,1,3),26,4⟩,⟨(2,8,0),(-2,1,1),12,5⟩)
  | 5=>(⟨(0,4,0),(-4,1,1),26,4⟩,⟨(-4,-8,-8),(-1,0,0),8,6⟩,⟨(0,-4,4),(-2,0,1),14,5⟩)
  | 6=>(⟨(0,2,-2),(4,-1,-3),26,4⟩,⟨(2,2,2),(4,-1,-1),26,4⟩,⟨(-2,-8,0),(2,-1,-1),12,5⟩)
  | _=>(⟨(-1,-2,-2),(4,-1,-3),26,4⟩,⟨(2,8,0),(2,0,-1),14,5⟩,⟨(1,-2,2),(4,-1,-1),26,4⟩)
private def model13 (n:ℕ):Model:=
  match n%8 with
  | 0=>(⟨(0,-4,0),(4,-1,-3),26,4⟩,⟨(-4,8,-8),(1,0,-1),8,6⟩,⟨(4,4,4),(2,0,-1),14,5⟩)
  | 1=>(⟨(0,2,-2),(4,-1,-3),26,4⟩,⟨(6,0,8),(2,-1,-1),12,5⟩,⟨(-2,-2,-2),(4,-3,-3),26,4⟩)
  | 2=>(⟨(3,2,2),(4,-1,-3),26,4⟩,⟨(1,-2,2),(4,-3,-3),26,4⟩,⟨(-6,0,-8),(2,-1,-2),14,5⟩)
  | 3=>(⟨(4,0,4),(4,-1,-3),26,4⟩,⟨(-4,-4,-4),(2,-1,-2),14,5⟩,⟨(-4,8,-8),(1,0,-1),8,6⟩)
  | 4=>(⟨(4,0,4),(-2,-1,3),26,4⟩,⟨(-8,4,-4),(-1,0,1),8,6⟩,⟨(-4,-4,-4),(-1,-1,1),14,4⟩)
  | 5=>(⟨(0,4,0),(-1,1,2),14,5⟩,⟨(-4,-4,0),(-1,0,2),14,4⟩,⟨(8,0,4),(0,0,1),8,6⟩)
  | 6=>(⟨(4,4,2),(-1,1,2),14,5⟩,⟨(-4,0,-2),(-2,1,2),14,5⟩,⟨(0,-4,2),(-1,0,2),14,4⟩)
  | _=>(⟨(4,0,4),(-1,1,2),14,5⟩,⟨(0,8,-4),(-1,1,1),8,6⟩,⟨(-4,-4,0),(-2,1,2),14,5⟩)
private def model14 (n:ℕ):Model:=
  match n%8 with
  | 0=>(⟨(-4,-2,2),(0,-1,1),12,5⟩,⟨(0,-2,-2),(2,-3,1),26,4⟩,⟨(4,4,4),(1,-1,1),14,4⟩)
  | 1=>(⟨(-4,-6,-2),(0,-1,1),12,5⟩,⟨(4,0,0),(1,-1,1),14,4⟩,⟨(0,2,2),(0,-1,3),26,4⟩)
  | 2=>(⟨(-4,-6,-2),(0,-1,1),12,5⟩,⟨(4,2,2),(0,-1,3),26,4⟩,⟨(-4,0,0),(-1,0,2),14,4⟩)
  | 3=>(⟨(4,-2,2),(0,-1,1),12,5⟩,⟨(4,4,4),(-1,0,2),14,4⟩,⟨(-4,-2,-2),(-2,-1,3),26,4⟩)
  | 4=>(⟨(4,2,6),(0,-1,1),12,5⟩,⟨(-4,-2,-2),(0,-3,1),26,4⟩,⟨(4,0,0),(1,-2,0),14,4⟩)
  | 5=>(⟨(-4,-2,2),(0,-1,1),12,5⟩,⟨(-4,-4,-4),(1,-2,0),14,4⟩,⟨(4,2,2),(2,-3,1),26,4⟩)
  | 6=>(⟨(4,-2,2),(0,-1,1),12,5⟩,⟨(0,2,2),(-2,-1,3),26,4⟩,⟨(-4,-4,-4),(-1,-1,1),14,4⟩)
  | _=>(⟨(4,2,6),(0,-1,1),12,5⟩,⟨(-4,0,0),(-1,-1,1),14,4⟩,⟨(0,-2,-2),(0,-3,1),26,4⟩)
private def model15 (n:ℕ):Model:=
  match n%8 with
  | 0=>(⟨(4,4,0),(-2,3,3),26,4⟩,⟨(-12,-4,-4),(-1,1,1),8,6⟩,⟨(0,-4,4),(-1,1,2),14,5⟩)
  | 1=>(⟨(-2,0,0),(-2,3,3),26,4⟩,⟨(6,-2,6),(0,1,1),12,5⟩,⟨(0,2,-2),(0,3,1),26,4⟩)
  | 2=>(⟨(1,-1,3),(-2,3,3),26,4⟩,⟨(3,1,1),(0,3,1),26,4⟩,⟨(-6,2,-6),(-1,2,1),14,5⟩)
  | 3=>(⟨(4,0,4),(-2,3,3),26,4⟩,⟨(0,4,-4),(-1,2,1),14,5⟩,⟨(-12,-4,-4),(-1,1,1),8,6⟩)
  | 4=>(⟨(3,1,1),(0,1,3),26,4⟩,⟨(1,3,-1),(-2,3,3),26,4⟩,⟨(-6,-6,2),(-1,1,2),14,5⟩)
  | 5=>(⟨(0,-2,2),(0,1,3),26,4⟩,⟨(6,6,-2),(0,1,1),12,5⟩,⟨(-2,0,0),(-2,3,3),26,4⟩)
  | 6=>(⟨(-1,1,1),(0,1,3),26,4⟩,⟨(2,-6,2),(1,0,1),14,5⟩,⟨(1,3,-1),(2,1,1),26,4⟩)
  | _=>(⟨(0,-2,2),(0,1,3),26,4⟩,⟨(2,0,0),(2,1,1),26,4⟩,⟨(-2,6,-2),(0,1,1),12,5⟩)
def model (n:ℕ):Model:=
  match n/8 with
  | 0=>model0 n
  | 1=>model1 n
  | 2=>model2 n
  | 3=>model3 n
  | 4=>model4 n
  | 5=>model5 n
  | 6=>model6 n
  | 7=>model7 n
  | 8=>model8 n
  | 9=>model9 n
  | 10=>model10 n
  | 11=>model11 n
  | 12=>model12 n
  | 13=>model13 n
  | 14=>model14 n
  | _=>model15 n
def step (a:Axis) (p:Vec):Vec × ℕ × Bool:=
  let n:=dot a.normal p
  let s:=shiftCount n
  (shiftVector a.ray s,s*a.len,decide (n ≤ 4*(a.bound:ℤ)))
def localFold (p:Vec):Vec × ℕ × Bool:=
  let (a,b,c):=model (locate p).val
  let (u,i,f):=step a p
  let (v,j,g):=step b p
  let (w,k,h):=step c p
  (p-u-v-w,i+j+k,f && g && h)
def row (p:Vec):ℕ × ℕ:=
  let (b,c,_):=localFold p
  let code:=anchorCode b
  (c+(code >>> 9),offsets (code%512))
def val (s:ℕ) (r:ℕ × ℕ):=r.1+(r.2 >>> (4*s)) % 16
def star (p:Vec):=#[row p,row (p+(-1,0,0)),row (p+(-1,0,1)),row (p+(-1,1,0)),row (p+(-1,1,1)),row (p+(0,-1,0)),row (p+(0,0,-1)),row (p+(0,0,1)),row (p+(0,1,0)),row (p+(1,-1,-1)),row (p+(1,-1,0)),row (p+(1,0,-1)),row (p+(1,0,0))]
def check (p:Vec):Bool:=
  let b:=star p
  let a:=b[0]!
  (val 0 a == 1+min (min (val 1 a) (val 2 a)) (min (val 3 a) (val 4 a))) &&
  (val 1 a == 1+min (min (val 0 a) (val 2 a)) (min (val 5 a) (val 6 a))) &&
  (val 2 a == 1+min (min (val 0 a) (val 1 a)) (min (val 7 a) (val 8 a))) &&
  (val 3 a == 1+min (min (val 0 a) (val 9 a)) (min (val 10 a) (val 11 a))) &&
  (if p=0 then val 4 a == 0 else (val 4 a == 1+min (min (val 0 a) (val 6 a)) (min (val 8 a) (val 12 a)))) &&
  (val 5 a == 1+min (min (val 1 a) (val 13 a)) (min (val 14 a) (val 15 a))) &&
  (val 6 a == 1+min (min (val 1 a) (val 4 a)) (min (val 8 a) (val 16 a))) &&
  (val 7 a == 1+min (min (val 2 a) (val 17 a)) (min (val 18 a) (val 19 a))) &&
  (val 8 a == 1+min (min (val 2 a) (val 4 a)) (min (val 6 a) (val 20 a))) &&
  (val 9 a == 1+min (min (val 3 a) (val 10 a)) (min (val 21 a) (val 22 a))) &&
  (val 10 a == 1+min (min (val 3 a) (val 9 a)) (min (val 23 a) (val 24 a))) &&
  (val 11 a == 1+min (min (val 3 a) (val 22 a)) (min (val 24 a) (val 25 a))) &&
  (val 12 a == 1+min (min (val 4 a) (val 26 a)) (min (val 27 a) (val 28 a))) &&
  (val 13 a == 1+min (min (val 5 a) (val 29 a)) (min (val 30 a) (val 31 a))) &&
  (val 14 a == 1+min (min (val 5 a) (val 15 a)) (min (val 29 a) (val 32 a))) &&
  (val 15 a == 1+min (min (val 5 a) (val 14 a)) (min (val 30 a) (val 33 a))) &&
  (val 16 a == 1+min (min (val 6 a) (val 34 a)) (min (val 35 a) (val 36 a))) &&
  (val 17 a == 1+min (min (val 7 a) (val 18 a)) (min (val 37 a) (val 38 a))) &&
  (val 18 a == 1+min (min (val 7 a) (val 17 a)) (min (val 39 a) (val 40 a))) &&
  (val 19 a == 1+min (min (val 7 a) (val 38 a)) (min (val 40 a) (val 41 a))) &&
  (val 20 a == 1+min (min (val 8 a) (val 42 a)) (min (val 43 a) (val 44 a))) &&
  (val 21 a == 1+min (min (val 9 a) (val 32 a)) (min (val 43 (b[12]!)) (val 44 (b[12]!)))) &&
  (val 22 a == 1+min (min (val 9 a) (val 11 a)) (min (val 24 a) (val 38 (b[8]!)))) &&
  (val 23 a == 1+min (min (val 10 a) (val 34 (b[7]!))) (min (val 35 (b[7]!)) (val 39 a))) &&
  (val 24 a == 1+min (min (val 10 a) (val 11 a)) (min (val 22 a) (val 30 (b[4]!)))) &&
  (val 25 a == 1+min (min (val 11 a) (val 31 (b[4]!))) (min (val 41 (b[8]!)) (val 45 a))) &&
  (val 26 a == 1+min (min (val 12 a) (val 27 a)) (min (val 33 (b[3]!)) (val 35 a))) &&
  (val 27 a == 1+min (min (val 12 a) (val 26 a)) (min (val 37 (b[3]!)) (val 43 a))) &&
  (val 28 a == 1+min (min (val 12 a) (val 33 (b[3]!))) (min (val 37 (b[3]!)) (val 45 a))) &&
  (val 29 a == 1+min (min (val 13 a) (val 14 a)) (min (val 30 a) (val 40 (b[11]!)))) &&
  (val 30 a == 1+min (min (val 13 a) (val 15 a)) (min (val 24 (b[9]!)) (val 29 a))) &&
  (val 31 a == 1+min (min (val 13 a) (val 25 (b[9]!))) (min (val 41 (b[11]!)) (val 46 a))) &&
  (val 32 a == 1+min (min (val 14 a) (val 21 a)) (min (val 42 (b[12]!)) (val 44 (b[12]!)))) &&
  (val 33 a == 1+min (min (val 15 a) (val 26 (b[10]!))) (min (val 28 (b[10]!)) (val 37 a))) &&
  (val 34 a == 1+min (min (val 16 a) (val 23 (b[6]!))) (min (val 39 (b[6]!)) (val 46 a))) &&
  (val 35 a == 1+min (min (val 16 a) (val 23 (b[6]!))) (min (val 26 a) (val 36 a))) &&
  (val 36 a == 1+min (min (val 16 a) (val 35 a)) (min (val 39 (b[6]!)) (val 42 a))) &&
  (val 37 a == 1+min (min (val 17 a) (val 27 (b[10]!))) (min (val 28 (b[10]!)) (val 33 a))) &&
  (val 38 a == 1+min (min (val 17 a) (val 19 a)) (min (val 22 (b[5]!)) (val 40 a))) &&
  (val 39 a == 1+min (min (val 18 a) (val 23 a)) (min (val 34 (b[7]!)) (val 36 (b[7]!)))) &&
  (val 40 a == 1+min (min (val 18 a) (val 19 a)) (min (val 29 (b[2]!)) (val 38 a))) &&
  (val 41 a == 1+min (min (val 19 a) (val 25 (b[5]!))) (min (val 31 (b[2]!)) (val 47 a))) &&
  (val 42 a == 1+min (min (val 20 a) (val 32 (b[1]!))) (min (val 36 a) (val 43 a))) &&
  (val 43 a == 1+min (min (val 20 a) (val 21 (b[1]!))) (min (val 27 a) (val 42 a))) &&
  (val 44 a == 1+min (min (val 20 a) (val 21 (b[1]!))) (min (val 32 (b[1]!)) (val 47 a))) &&
  (val 45 a == 1+min (min (val 25 a) (val 28 a)) (min (val 46 (b[4]!)) (val 47 (b[8]!)))) &&
  (val 46 a == 1+min (min (val 31 a) (val 34 a)) (min (val 45 (b[9]!)) (val 47 (b[11]!)))) &&
  (val 47 a == 1+min (min (val 41 a) (val 44 a)) (min (val 45 (b[5]!)) (val 46 (b[2]!))))
end OpenMath.A299896.Quick
namespace OpenMath.A299896.Quick
open BarData BarTable
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private def shifted (p e:Vec):Vec:=if e=0 then p else p+e
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem shifted_eq (p e:Vec):shifted p e=p+e:=by
  by_cases h:e=0 <;> simp [shifted,h]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private def quickAt (p:Vec) (s:Fin 48):Bool:=
  let v:=val s.val (row p)
  let (a,b,c,d):=moves[s.val]!
  let cost:=fun e:Neighbor=>val e.1.val (row (shifted p e.2))
  let ordinary:=v == 1+min (min (cost a) (cost b)) (min (cost c) (cost d))
  if s=4 then (if p=0 then v == 0 else ordinary) else ordinary
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem quickAt_eq (hval:∀ p (s:Fin 48),val s.val (row p)=distance p s)
    (p:Vec) (s:Fin 48):quickAt p s=localOK p s:=by
  generalize he:moves[s.val]! =quad
  obtain ⟨a,b,c,d⟩:=quad
  by_cases hs:s=4 <;> by_cases hp:p=0 <;>
    simp only [quickAt,localOK,he,hs,hp,and_true,and_false,
      if_true,if_false,shifted_eq,hval]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem all_labels:List.finRange 48=[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47]:=by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem fold_checks {α:Type*} (f:α → Bool) (l:List α) (start:Bool) :
    l.foldl (fun b x=>b && f x) start=(start && l.all f):=by
  induction l generalizing start with
  | nil=>simp
  | cons a l ih=>simp [ih,Bool.and_assoc]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem check_eq_all (p:Vec):check p=(List.finRange 48).all (quickAt p):=by
  rw [← Bool.true_and ((List.finRange 48).all (quickAt p)),← fold_checks,all_labels]
  rfl
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem check_eq_cellOK (hval:∀ p (s:Fin 48),val s.val (row p)=distance p s)
    (p:Vec):check p=cellOK p:=by
  rw [check_eq_all]
  unfold cellOK
  congr 1
  funext s
  exact quickAt_eq hval p s
end OpenMath.A299896.Quick
namespace OpenMath.A299896.Quick
open BarData
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def canonicalAxis (c:Fin 128) (j:Fin 3):Axis:=
  let i:=activeRay c j
  ⟨row4 c j,ray i,length i,3+variation i⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem model_eq :
    ∀ c:Fin 128,model c.val=(canonicalAxis c 0,canonicalAxis c 1,canonicalAxis c 2):=by
  decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem offset_eq:∀ i:Fin 512,
    FastBarTable.offsets i=BarTable.offsets[i.val]?.getD 0:=by
  decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem localFold_eq_foldIn (p:Vec) :
    localFold p=foldIn (FastChart.locate p) p:=by
  unfold localFold
  rw [model_eq]
  change _=foldIn (locate p) p
  simp only [step,canonicalAxis,foldIn,Nat.cast_add,Nat.cast_ofNat]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem row_value {F:RationalFan (Fin 66) (Fin 128) Vec} (M:ChartModel F)
    (p:Vec) (s:Fin 48):val s.val (row p)=BarTable.distance p s:=by
  unfold row
  rw [localFold_eq_foldIn,← M.fold_eq_foldIn (FastChart.locates p)]
  generalize hh:fold p=f
  rw [BarTable.distance,hh]
  rcases f with ⟨b,c,t⟩
  change c+(FastBarTable.anchorCode b >>> 9) +
      ((FastBarTable.offsets (FastBarTable.anchorCode b % 512) >>> (4*s.val)) % 16) =
    c+((FastBarTable.anchorCode b >>> 9) +
      ((BarTable.offsets[FastBarTable.anchorCode b % 512]?.getD 0 >>> (4*s.val)) % 16))
  rw [offset_eq ⟨_,Nat.mod_lt _ (by decide)⟩,Nat.add_assoc]
end OpenMath.A299896.Quick
namespace OpenMath.A299896
open OMA.S_oeis_a299896
theorem metric_of_scan
    (scan:∀ c,CoreScan.checkCone Quick.check c=true) (x:Vertex) :
    bar.edist origin x=BarTable.distance x.2 x.1:=by
  apply BarTable.edist_eq_distance
  intro p hp
  rw [← Quick.check_eq_cellOK (Quick.row_value BarData.model)]
  exact CoreScan.core_checked_of_cones BarData.model Quick.check scan p hp
theorem metric_of_tight_scan
    (scan:∀ c,CoreScan.checkConeAt 2 Quick.check c=true) (x:Vertex) :
    bar.edist origin x=BarTable.distance x.2 x.1:=by
  apply BarTable.edist_eq_distance_of_coreAt BarData.fan BarData.model 2 (by decide)
    BarTable.edge_coordinate_drop _ x
  intro p hp
  rw [← Quick.check_eq_cellOK (Quick.row_value BarData.model)]
  exact CoreScan.core_checked_of_conesAt BarData.model 2 Quick.check scan p hp
end OpenMath.A299896
open OpenMath.A299896
namespace OpenMath.A299896.Cached
open CoreScan BarData
def points (bound:ℕ) (c:Fin 128):List Vec:=
  (List.range 4).flatMap fun r₀=>(List.range 4).flatMap fun r₁=>
  (List.range 4).flatMap fun r₂=>
    if divisible4 (coeffPoint c r₀ r₁ r₂) then
      (List.range (widthAt bound c 0 r₀)).flatMap fun m₀=>
      (List.range (widthAt bound c 1 r₁)).flatMap fun m₁=>
      (List.range (widthAt bound c 2 r₂)).flatMap fun m₂=>
        let p:=point c r₀ r₁ r₂ m₀ m₁ m₂
        if FastChart.locate p == c then [p] else []
    else []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
 theorem all_points (bound:ℕ) (ok:Vec → Bool) (c:Fin 128) :
    (points bound c).all ok=checkConeAt bound ok c:=by
  simp only [points,checkConeAt,checkRowAt,List.all_flatMap]
  congr 1
  funext r₀
  congr 1
  funext r₁
  congr 1
  funext r₂
  split <;> simp_all
  congr 1
  funext m₀
  congr 1
  funext m₁
  congr 1
  funext m₂
  split <;> simp_all
end OpenMath.A299896.Cached
namespace OpenMath.A299896.Norm
open Quick BarData
def withNat {α:Type} (n:ℕ) (f:ℕ → α):α:=
 match n with
 | 0=> f 0
 | n+1=> f (n+1)
def withInt {α:Type} (n:ℤ) (f:ℤ → α):α:=
 match n with
 | .ofNat a=> withNat a fun x=> f (.ofNat x)
 | .negSucc a=> withNat a fun x=> f (.negSucc x)
def withVec {α:Type} (p:Vec) (f:Vec → α):α:=
 withInt p.1 fun x=> withInt p.2.1 fun y=> withInt p.2.2 fun z=> f (x,y,z)
theorem withNat_eq {α:Type} (n:ℕ) (f:ℕ → α):withNat n f = f n:=by cases n <;> rfl
theorem withInt_eq {α:Type} (n:ℤ) (f:ℤ → α):withInt n f = f n:=by cases n <;> simp [withInt,withNat_eq]
theorem withVec_eq {α:Type} (p:Vec) (f:Vec → α):withVec p f = f p:=by simp [withVec,withInt_eq]
def forceRow (p:Vec):=withVec p row
def star (p:Vec):=#[forceRow p,forceRow (p+(-1,0,0)),forceRow (p+(-1,0,1)),forceRow (p+(-1,1,0)),forceRow (p+(-1,1,1)),forceRow (p+(0,-1,0)),forceRow (p+(0,0,-1)),forceRow (p+(0,0,1)),forceRow (p+(0,1,0)),forceRow (p+(1,-1,-1)),forceRow (p+(1,-1,0)),forceRow (p+(1,0,-1)),forceRow (p+(1,0,0))]
def checkBody (p:Vec):Bool:=
  let b:=star p
  let a:=b[0]!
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
def check (p:Vec):=withVec p checkBody
theorem check_eq (p:Vec):check p = Quick.check p:=by
 simp only [check,withVec_eq,checkBody,Quick.check,star,Quick.star,forceRow]
theorem all_eq (ps:List Vec):ps.all check = ps.all Quick.check:=by
 congr 1
 funext p
 exact check_eq p
end OpenMath.A299896.Norm
namespace OpenMath.A299896.CoreCertificate
open BarData
def decodeLocal (b:BarData.Vec) (sx sy:ℕ) (codes:List ℕ):List BarData.Vec:=
  codes.map fun a=>
    (((a%sx:ℕ):ℤ)+b.1,(((a/sx)%sy:ℕ):ℤ)+b.2.1,((a/(sx*sy):ℕ):ℤ)+b.2.2)
def p0:List BarData.Vec:=decodeLocal (3,-21,-13) 16 32 [5920,5377,4834,4291,3748,5378,4835,4292,3749,3206,4836,4293,3750,3207,2664,4294,3751,3208,2665,2122,5393,4850,4307,3764,3221,4851,4308,3765,3222,2679,4309,3766,3223,2680,2137,3767,3224,2681,2138,1595,4866,4323,3780,3237,2694,4324,3781,3238,2695,2152,3782,3239,2696,2153,1610,3240,2697,2154,1611,1068,4339,3796,3253,2710,2167,3797,3254,2711,2168,1625,3255,2712,2169,1626,1083,2713,2170,1627,1084,541,3812,3269,2726,2183,1640,3270,2727,2184,1641,1098,2728,2185,1642,1099,556,2186,1643,1100,557,14]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e0:Cached.points 2 0=p0:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v0:p0.all Norm.check=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem c0:CoreScan.checkConeAt 2 Quick.check (0:Fin 128)=true:=by
  rw [← Cached.all_points,e0,← Norm.all_eq]
  exact v0
def p1:List BarData.Vec:=decodeLocal (-15,1,-7) 16 8 [782,669,556,796,683,570,810,697,584,824,711,598,838,725,612,653,540,427,667,554,441,681,568,455,695,582,469,709,596,483,524,411,298,538,425,312,552,439,326,566,453,340,580,467,354,395,282,169,409,296,183,423,310,197,437,324,211,451,338,225,266,153,40,280,167,54,294,181,68,308,195,82,322,209,96,781,668,555,795,682,569,809,696,583,823,710,597,652,539,426,666,553,440,680,567,454,694,581,468,523,410,297,537,424,311,551,438,325,565,452,339,394,281,168,408,295,182,422,309,196,436,323,210]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e1:Cached.points 2 1=p1:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v1:p1.all Norm.check=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem c1:CoreScan.checkConeAt 2 Quick.check (1:Fin 128)=true:=by
  rw [← Cached.all_points,e1,← Norm.all_eq]
  exact v1
def p2:List BarData.Vec:=decodeLocal (-7,1,-12) 8 4 [326,294,262,230,198,301,269,237,205,173,276,244,212,180,148,293,261,229,197,165,268,236,204,172,140,243,211,179,147,115,260,228,196,164,132,235,203,171,139,107,210,178,146,114,82,227,195,163,131,99,202,170,138,106,74,177,145,113,81,49,194,162,130,98,66,169,137,105,73,41,144,112,80,48,16]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e2:Cached.points 2 2=p2:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v2:p2.all Norm.check=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem c2:CoreScan.checkConeAt 2 Quick.check (2:Fin 128)=true:=by
  rw [← Cached.all_points,e2,← Norm.all_eq]
  exact v2
def p3:List BarData.Vec:=decodeLocal (4,-22,-18) 32 32 [15968,14913,13858,12803,11748,10693,14882,13827,12772,11717,10662,9607,13796,12741,11686,10631,9576,8521,12710,11655,10600,9545,8490,7435,11624,10569,9514,8459,7404,6349,12804,11749,10694,9639,8584,7529,11718,10663,9608,8553,7498,6443,10632,9577,8522,7467,6412,5357,9546,8491,7436,6381,5326,4271,8460,7405,6350,5295,4240,3185,9640,8585,7530,6475,5420,4365,8554,7499,6444,5389,4334,3279,7468,6413,5358,4303,3248,2193,6382,5327,4272,3217,2162,1107,5296,4241,3186,2131,1076,21]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e3:Cached.points 2 3=p3:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v3:p3.all Norm.check=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem c3:CoreScan.checkConeAt 2 Quick.check (3:Fin 128)=true:=by
  rw [← Cached.all_points,e3,← Norm.all_eq]
  exact v3
def p4:List BarData.Vec:=decodeLocal (1,-22,-18) 16 32 [9040,8497,7954,7411,6868,8513,7970,7427,6884,6341,7986,7443,6900,6357,5814,7459,6916,6373,5830,5287,6932,6389,5846,5303,4760,7458,6915,6372,5829,5286,6931,6388,5845,5302,4759,6404,5861,5318,4775,4232,5877,5334,4791,4248,3705,5350,4807,4264,3721,3178,5876,5333,4790,4247,3704,5349,4806,4263,3720,3177,4822,4279,3736,3193,2650,4295,3752,3209,2666,2123,3768,3225,2682,2139,1596,4294,3751,3208,2665,2122,3767,3224,2681,2138,1595,3240,2697,2154,1611,1068,2713,2170,1627,1084,541,2186,1643,1100,557,14]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e4:Cached.points 2 4=p4:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v4:p4.all Norm.check=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem c4:CoreScan.checkConeAt 2 Quick.check (4:Fin 128)=true:=by
  rw [← Cached.all_points,e4,← Norm.all_eq]
  exact v4
def p5:List BarData.Vec:=decodeLocal (2,-18,-22) 16 32 [9984,9457,8930,8403,7876,8945,8418,7891,7364,6837,7906,7379,6852,6325,5798,6867,6340,5813,5286,4759,8402,7875,7348,6821,6294,7363,6836,6309,5782,5255,6324,5797,5270,4743,4216,5285,4758,4231,3704,3177,6820,6293,5766,5239,4712,5781,5254,4727,4200,3673,4742,4215,3688,3161,2634,3703,3176,2649,2122,1595,5238,4711,4184,3657,3130,4199,3672,3145,2618,2091,3160,2633,2106,1579,1052,2121,1594,1067,540,13]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e5:Cached.points 2 5=p5:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v5:p5.all Norm.check=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem c5:CoreScan.checkConeAt 2 Quick.check (5:Fin 128)=true:=by
  rw [← Cached.all_points,e5,← Norm.all_eq]
  exact v5
def p6:List BarData.Vec:=decodeLocal (-25,3,2) 32 32 [22,1108,2194,3280,1077,2163,3249,4335,2132,3218,4304,5390,3187,4273,5359,6445,4242,5328,6414,7500,3186,4272,5358,6444,4241,5327,6413,7499,5296,6382,7468,8554,6351,7437,8523,9609,7406,8492,9578,10664,6350,7436,8522,9608,7405,8491,9577,10663,8460,9546,10632,11718,9515,10601,11687,12773,10570,11656,12742,13828,9514,10600,11686,12772,10569,11655,12741,13827,11624,12710,13796,14882,12679,13765,14851,15937,13734,14820,15906,16992]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e6:Cached.points 2 6=p6:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v6:p6.all Norm.check=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem c6:CoreScan.checkConeAt 2 Quick.check (6:Fin 128)=true:=by
  rw [← Cached.all_points,e6,← Norm.all_eq]
  exact v6
def p7:List BarData.Vec:=decodeLocal (1,-7,-22) 4 8 [632,565,498,431,600,533,466,399,568,501,434,367,536,469,402,335,504,437,370,303,532,465,398,331,500,433,366,299,468,401,334,267,436,369,302,235,404,337,270,203,432,365,298,231,400,333,266,199,368,301,234,167,336,269,202,135,304,237,170,103,332,265,198,131,300,233,166,99,268,201,134,67,236,169,102,35,204,137,70,3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e7:Cached.points 2 7=p7:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v7:p7.all Norm.check=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem c7:CoreScan.checkConeAt 2 Quick.check (7:Fin 128)=true:=by
  rw [← Cached.all_points,e7,← Norm.all_eq]
  exact v7
def p8:List BarData.Vec:=decodeLocal (-4,-3,-18) 8 4 [572,540,508,476,444,539,507,475,443,411,506,474,442,410,378,473,441,409,377,345,440,408,376,344,312,468,436,404,372,340,435,403,371,339,307,402,370,338,306,274,369,337,305,273,241,336,304,272,240,208,364,332,300,268,236,331,299,267,235,203,298,266,234,202,170,265,233,201,169,137,232,200,168,136,104,260,228,196,164,132,227,195,163,131,99,194,162,130,98,66,161,129,97,65,33,128,96,64,32,0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e8:Cached.points 2 8=p8:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v8:p8.all Norm.check=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem c8:CoreScan.checkConeAt 2 Quick.check (8:Fin 128)=true:=by
  rw [← Cached.all_points,e8,← Norm.all_eq]
  exact v8
def p9:List BarData.Vec:=decodeLocal (1,-4,-21) 8 8 [1248,1184,1120,1056,992,928,1113,1049,985,921,857,793,978,914,850,786,722,658,843,779,715,651,587,523,708,644,580,516,452,388,1121,1057,993,929,865,801,986,922,858,794,730,666,851,787,723,659,595,531,716,652,588,524,460,396,581,517,453,389,325,261,994,930,866,802,738,674,859,795,731,667,603,539,724,660,596,532,468,404,589,525,461,397,333,269,454,390,326,262,198,134,867,803,739,675,611,547,732,668,604,540,476,412,597,533,469,405,341,277,462,398,334,270,206,142,327,263,199,135,71,7]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e9:Cached.points 2 9=p9:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v9:p9.all Norm.check=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem c9:CoreScan.checkConeAt 2 Quick.check (9:Fin 128)=true:=by
  rw [← Cached.all_points,e9,← Norm.all_eq]
  exact v9
def p10:List BarData.Vec:=decodeLocal (1,-3,1) 8 4 [24,56,88,120,152,184,57,89,121,153,185,217,90,122,154,186,218,250,123,155,187,219,251,283,49,81,113,145,177,209,82,114,146,178,210,242,115,147,179,211,243,275,148,180,212,244,276,308,74,106,138,170,202,234,107,139,171,203,235,267,140,172,204,236,268,300,173,205,237,269,301,333,99,131,163,195,227,259,132,164,196,228,260,292,165,197,229,261,293,325,198,230,262,294,326,358]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e10:Cached.points 2 10=p10:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v10:p10.all Norm.check=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem c10:CoreScan.checkConeAt 2 Quick.check (10:Fin 128)=true:=by
  rw [← Cached.all_points,e10,← Norm.all_eq]
  exact v10
def p11:List BarData.Vec:=decodeLocal (2,-7,1) 16 8 [97,226,355,484,83,212,341,470,69,198,327,456,55,184,313,442,210,339,468,597,196,325,454,583,182,311,440,569,168,297,426,555,323,452,581,710,309,438,567,696,295,424,553,682,281,410,539,668,436,565,694,823,422,551,680,809,408,537,666,795,394,523,652,781,96,225,354,483,82,211,340,469,68,197,326,455,54,183,312,441,209,338,467,596,195,324,453,582,181,310,439,568,167,296,425,554,322,451,580,709,308,437,566,695,294,423,552,681,280,409,538,667]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e11:Cached.points 2 11=p11:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v11:p11.all Norm.check=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem c11:CoreScan.checkConeAt 2 Quick.check (11:Fin 128)=true:=by
  rw [← Cached.all_points,e11,← Norm.all_eq]
  exact v11
def p12:List BarData.Vec:=decodeLocal (2,-17,1) 16 16 [240,225,210,195,180,450,435,420,405,390,660,645,630,615,600,870,855,840,825,810,481,466,451,436,421,691,676,661,646,631,901,886,871,856,841,1111,1096,1081,1066,1051,722,707,692,677,662,932,917,902,887,872,1142,1127,1112,1097,1082,1352,1337,1322,1307,1292]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e12:Cached.points 2 12=p12:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v12:p12.all Norm.check=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem c12:CoreScan.checkConeAt 2 Quick.check (12:Fin 128)=true:=by
  rw [← Cached.all_points,e12,← Norm.all_eq]
  exact v12
def p13:List BarData.Vec:=decodeLocal (3,-12,1) 16 16 [160,146,132,118,145,131,117,103,130,116,102,88,115,101,87,73,100,86,72,58,85,71,57,43,401,387,373,359,386,372,358,344,371,357,343,329,356,342,328,314,341,327,313,299,326,312,298,284,642,628,614,600,627,613,599,585,612,598,584,570,597,583,569,555,582,568,554,540,567,553,539,525]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e13:Cached.points 2 13=p13:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v13:p13.all Norm.check=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem c13:CoreScan.checkConeAt 2 Quick.check (13:Fin 128)=true:=by
  rw [← Cached.all_points,e13,← Norm.all_eq]
  exact v13
def p14:List BarData.Vec:=decodeLocal (4,-22,-7) 32 32 [6752,5666,4580,3494,2408,6721,5635,4549,3463,2377,6690,5604,4518,3432,2346,6659,5573,4487,3401,2315,6628,5542,4456,3370,2284,6597,5511,4425,3339,2253,5636,4550,3464,2378,1292,5605,4519,3433,2347,1261,5574,4488,3402,2316,1230,5543,4457,3371,2285,1199,5512,4426,3340,2254,1168,5481,4395,3309,2223,1137,4520,3434,2348,1262,176,4489,3403,2317,1231,145,4458,3372,2286,1200,114,4427,3341,2255,1169,83,4396,3310,2224,1138,52,4365,3279,2193,1107,21]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e14:Cached.points 2 14=p14:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v14:p14.all Norm.check=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem c14:CoreScan.checkConeAt 2 Quick.check (14:Fin 128)=true:=by
  rw [← Cached.all_points,e14,← Norm.all_eq]
  exact v14
def p15:List BarData.Vec:=decodeLocal (3,-20,1) 16 32 [256,722,1188,241,707,1173,226,692,1158,211,677,1143,196,662,1128,225,691,1157,210,676,1142,195,661,1127,180,646,1112,165,631,1097,194,660,1126,179,645,1111,164,630,1096,149,615,1081,134,600,1066,163,629,1095,148,614,1080,133,599,1065,118,584,1050,103,569,1035]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e15:Cached.points 2 15=p15:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v15:p15.all Norm.check=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem c15:CoreScan.checkConeAt 2 Quick.check (15:Fin 128)=true:=by
  rw [← Cached.all_points,e15,← Norm.all_eq]
  exact v15
def p16:List BarData.Vec:=decodeLocal (1,-19,-4) 16 32 [2336,2321,2306,2291,2276,1794,1779,1764,1749,1734,1252,1237,1222,1207,1192,710,695,680,665,650,168,153,138,123,108,2305,2290,2275,2260,2245,1763,1748,1733,1718,1703,1221,1206,1191,1176,1161,679,664,649,634,619,137,122,107,92,77,2274,2259,2244,2229,2214,1732,1717,1702,1687,1672,1190,1175,1160,1145,1130,648,633,618,603,588,106,91,76,61,46,2243,2228,2213,2198,2183,1701,1686,1671,1656,1641,1159,1144,1129,1114,1099,617,602,587,572,557,75,60,45,30,15]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e16:Cached.points 2 16=p16:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v16:p16.all Norm.check=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem c16:CoreScan.checkConeAt 2 Quick.check (16:Fin 128)=true:=by
  rw [← Cached.all_points,e16,← Norm.all_eq]
  exact v16
def p17:List BarData.Vec:=decodeLocal (1,-7,-3) 32 8 [992,708,424,140,962,678,394,110,932,648,364,80,902,618,334,50,872,588,304,20,993,709,425,141,963,679,395,111,933,649,365,81,903,619,335,51,873,589,305,21,994,710,426,142,964,680,396,112,934,650,366,82,904,620,336,52,874,590,306,22,995,711,427,143,965,681,397,113,935,651,367,83,905,621,337,53,875,591,307,23,996,712,428,144,966,682,398,114,936,652,368,84,906,622,338,54,876,592,308,24]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e17:Cached.points 2 17=p17:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v17:p17.all Norm.check=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem c17:CoreScan.checkConeAt 2 Quick.check (17:Fin 128)=true:=by
  rw [← Cached.all_points,e17,← Norm.all_eq]
  exact v17
def p18:List BarData.Vec:=decodeLocal (4,2,1) 16 8 [0,1,2,3,4,146,147,148,149,150,292,293,294,295,296,17,18,19,20,21,163,164,165,166,167,309,310,311,312,313,34,35,36,37,38,180,181,182,183,184,326,327,328,329,330]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e18:Cached.points 2 18=p18:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v18:p18.all Norm.check=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem c18:CoreScan.checkConeAt 2 Quick.check (18:Fin 128)=true:=by
  rw [← Cached.all_points,e18,← Norm.all_eq]
  exact v18
def p19:List BarData.Vec:=decodeLocal (2,-8,-24) 16 8 [2673,2418,2163,1908,2402,2147,1892,1637,2131,1876,1621,1366,1860,1605,1350,1095,1589,1334,1079,824,2403,2148,1893,1638,2132,1877,1622,1367,1861,1606,1351,1096,1590,1335,1080,825,1319,1064,809,554,2133,1878,1623,1368,1862,1607,1352,1097,1591,1336,1081,826,1320,1065,810,555,1049,794,539,284,1863,1608,1353,1098,1592,1337,1082,827,1321,1066,811,556,1050,795,540,285,779,524,269,14,2800,2545,2290,2035,2529,2274,2019,1764,2258,2003,1748,1493,1987,1732,1477,1222,2530,2275,2020,1765,2259,2004,1749,1494,1988,1733,1478,1223,1717,1462,1207,952,2260,2005,1750,1495,1989,1734,1479,1224,1718,1463,1208,953,1447,1192,937,682,1990,1735,1480,1225,1719,1464,1209,954,1448,1193,938,683,1177,922,667,412]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e19:Cached.points 2 19=p19:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v19:p19.all Norm.check=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem c19:CoreScan.checkConeAt 2 Quick.check (19:Fin 128)=true:=by
  rw [← Cached.all_points,e19,← Norm.all_eq]
  exact v19
def p20:List BarData.Vec:=decodeLocal (1,1,-22) 4 4 [272,256,240,224,208,192,241,225,209,193,177,161,210,194,178,162,146,130,179,163,147,131,115,99,228,212,196,180,164,148,197,181,165,149,133,117,166,150,134,118,102,86,135,119,103,87,71,55,184,168,152,136,120,104,153,137,121,105,89,73,122,106,90,74,58,42,91,75,59,43,27,11]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e20:Cached.points 2 20=p20:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v20:p20.all Norm.check=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem c20:CoreScan.checkConeAt 2 Quick.check (20:Fin 128)=true:=by
  rw [← Cached.all_points,e20,← Norm.all_eq]
  exact v20
def p21:List BarData.Vec:=decodeLocal (1,-4,-21) 32 8 [5248,4737,4226,3715,3204,4706,4195,3684,3173,2662,4164,3653,3142,2631,2120,3622,3111,2600,2089,1578,3080,2569,2058,1547,1036,4993,4482,3971,3460,2949,4451,3940,3429,2918,2407,3909,3398,2887,2376,1865,3367,2856,2345,1834,1323,2825,2314,1803,1292,781,4738,4227,3716,3205,2694,4196,3685,3174,2663,2152,3654,3143,2632,2121,1610,3112,2601,2090,1579,1068,2570,2059,1548,1037,526,4483,3972,3461,2950,2439,3941,3430,2919,2408,1897,3399,2888,2377,1866,1355,2857,2346,1835,1324,813,2315,1804,1293,782,271,4228,3717,3206,2695,2184,3686,3175,2664,2153,1642,3144,2633,2122,1611,1100,2602,2091,1580,1069,558,2060,1549,1038,527,16]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e21:Cached.points 2 21=p21:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v21:p21.all Norm.check=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem c21:CoreScan.checkConeAt 2 Quick.check (21:Fin 128)=true:=by
  rw [← Cached.all_points,e21,← Norm.all_eq]
  exact v21
def p22:List BarData.Vec:=decodeLocal (-25,3,1) 32 32 [22,1108,2194,3280,1138,2224,3310,4396,2254,3340,4426,5512,3370,4456,5542,6628,53,1139,2225,3311,1169,2255,3341,4427,2285,3371,4457,5543,3401,4487,5573,6659,84,1170,2256,3342,1200,2286,3372,4458,2316,3402,4488,5574,3432,4518,5604,6690,115,1201,2287,3373,1231,2317,3403,4489,2347,3433,4519,5605,3463,4549,5635,6721,146,1232,2318,3404,1262,2348,3434,4520,2378,3464,4550,5636,3494,4580,5666,6752]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e22:Cached.points 2 22=p22:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v22:p22.all Norm.check=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem c22:CoreScan.checkConeAt 2 Quick.check (22:Fin 128)=true:=by
  rw [← Cached.all_points,e22,← Norm.all_eq]
  exact v22
def p23:List BarData.Vec:=decodeLocal (-14,3,-6) 16 16 [1292,1307,1322,1337,1352,1367,1051,1066,1081,1096,1111,1126,810,825,840,855,870,885,569,584,599,614,629,644,1082,1097,1112,1127,1142,1157,841,856,871,886,901,916,600,615,630,645,660,675,359,374,389,404,419,434,872,887,902,917,932,947,631,646,661,676,691,706,390,405,420,435,450,465,149,164,179,194,209,224]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e23:Cached.points 2 23=p23:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v23:p23.all Norm.check=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem c23:CoreScan.checkConeAt 2 Quick.check (23:Fin 128)=true:=by
  rw [← Cached.all_points,e23,← Norm.all_eq]
  exact v23
def p24:List BarData.Vec:=decodeLocal (1,4,1) 4 16 [0,5,10,76,81,86,152,157,162,4,9,14,80,85,90,156,161,166,8,13,18,84,89,94,160,165,170,12,17,22,88,93,98,164,169,174,16,21,26,92,97,102,168,173,178,20,25,30,96,101,106,172,177,182]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e24:Cached.points 2 24=p24:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v24:p24.all Norm.check=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem c24:CoreScan.checkConeAt 2 Quick.check (24:Fin 128)=true:=by
  rw [← Cached.all_points,e24,← Norm.all_eq]
  exact v24
def p25:List BarData.Vec:=decodeLocal (-3,1,-3) 4 32 [387,394,401,408,271,278,285,292,155,162,169,176,39,46,53,60,391,398,405,412,275,282,289,296,159,166,173,180,43,50,57,64,395,402,409,416,279,286,293,300,163,170,177,184,47,54,61,68,399,406,413,420,283,290,297,304,167,174,181,188,51,58,65,72,403,410,417,424,287,294,301,308,171,178,185,192,55,62,69,76]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e25:Cached.points 2 25=p25:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v25:p25.all Norm.check=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem c25:CoreScan.checkConeAt 2 Quick.check (25:Fin 128)=true:=by
  rw [← Cached.all_points,e25,← Norm.all_eq]
  exact v25
def p26:List BarData.Vec:=decodeLocal (-17,1,-4) 16 4 [271,206,141,76,11,285,220,155,90,25,299,234,169,104,39,313,248,183,118,53,270,205,140,75,10,284,219,154,89,24,298,233,168,103,38,312,247,182,117,52,269,204,139,74,9,283,218,153,88,23,297,232,167,102,37,311,246,181,116,51,268,203,138,73,8,282,217,152,87,22,296,231,166,101,36,310,245,180,115,50,267,202,137,72,7,281,216,151,86,21,295,230,165,100,35,309,244,179,114,49,266,201,136,71,6,280,215,150,85,20,294,229,164,99,34,308,243,178,113,48]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e26:Cached.points 2 26=p26:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v26:p26.all Norm.check=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem c26:CoreScan.checkConeAt 2 Quick.check (26:Fin 128)=true:=by
  rw [← Cached.all_points,e26,← Norm.all_eq]
  exact v26
def p27:List BarData.Vec:=decodeLocal (1,2,-7) 4 32 [768,772,776,780,784,652,656,660,664,668,536,540,544,548,552,420,424,428,432,436,645,649,653,657,661,529,533,537,541,545,413,417,421,425,429,297,301,305,309,313,522,526,530,534,538,406,410,414,418,422,290,294,298,302,306,174,178,182,186,190,399,403,407,411,415,283,287,291,295,299,167,171,175,179,183,51,55,59,63,67]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e27:Cached.points 2 27=p27:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v27:p27.all Norm.check=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem c27:CoreScan.checkConeAt 2 Quick.check (27:Fin 128)=true:=by
  rw [← Cached.all_points,e27,← Norm.all_eq]
  exact v27
def p28:List BarData.Vec:=decodeLocal (1,1,-4) 8 16 [512,521,530,520,529,538,528,537,546,536,545,554,544,553,562,552,561,570,393,402,411,401,410,419,409,418,427,417,426,435,425,434,443,433,442,451,274,283,292,282,291,300,290,299,308,298,307,316,306,315,324,314,323,332,155,164,173,163,172,181,171,180,189,179,188,197,187,196,205,195,204,213,36,45,54,44,53,62,52,61,70,60,69,78,68,77,86,76,85,94]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e28:Cached.points 2 28=p28:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v28:p28.all Norm.check=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem c28:CoreScan.checkConeAt 2 Quick.check (28:Fin 128)=true:=by
  rw [← Cached.all_points,e28,← Norm.all_eq]
  exact v28
def p29:List BarData.Vec:=decodeLocal (1,-6,2) 4 8 [20,52,84,116,148,49,81,113,145,177,78,110,142,174,206,112,144,176,208,240,141,173,205,237,269,170,202,234,266,298,204,236,268,300,332,233,265,297,329,361,262,294,326,358,390,296,328,360,392,424,325,357,389,421,453,354,386,418,450,482]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e29:Cached.points 2 29=p29:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v29:p29.all Norm.check=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem c29:CoreScan.checkConeAt 2 Quick.check (29:Fin 128)=true:=by
  rw [← Cached.all_points,e29,← Norm.all_eq]
  exact v29
def p30:List BarData.Vec:=decodeLocal (-15,3,1) 16 32 [29,571,1113,1655,2197,60,602,1144,1686,2228,91,633,1175,1717,2259,572,1114,1656,2198,2740,603,1145,1687,2229,2771,634,1176,1718,2260,2802,1115,1657,2199,2741,3283,1146,1688,2230,2772,3314,1177,1719,2261,2803,3345,1658,2200,2742,3284,3826,1689,2231,2773,3315,3857,1720,2262,2804,3346,3888,13,555,1097,1639,44,586,1128,1670,75,617,1159,1701,556,1098,1640,2182,587,1129,1671,2213,618,1160,1702,2244,1099,1641,2183,2725,1130,1672,2214,2756,1161,1703,2245,2787,1642,2184,2726,3268,1673,2215,2757,3299,1704,2246,2788,3330]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e30:Cached.points 2 30=p30:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v30:p30.all Norm.check=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem c30:CoreScan.checkConeAt 2 Quick.check (30:Fin 128)=true:=by
  rw [← Cached.all_points,e30,← Norm.all_eq]
  exact v30
def p31:List BarData.Vec:=decodeLocal (-7,3,1) 8 32 [6,21,36,51,14,29,44,59,22,37,52,67,30,45,60,75,38,53,68,83,277,292,307,322,285,300,315,330,293,308,323,338,301,316,331,346,309,324,339,354,548,563,578,593,556,571,586,601,564,579,594,609,572,587,602,617,580,595,610,625,819,834,849,864,827,842,857,872,835,850,865,880,843,858,873,888,851,866,881,896]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e31:Cached.points 2 31=p31:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v31:p31.all Norm.check=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem c31:CoreScan.checkConeAt 2 Quick.check (31:Fin 128)=true:=by
  rw [← Cached.all_points,e31,← Norm.all_eq]
  exact v31
def p32:List BarData.Vec:=decodeLocal (-4,3,1) 8 32 [4,12,20,28,36,44,284,292,300,308,316,324,564,572,580,588,596,604,275,283,291,299,307,315,555,563,571,579,587,595,835,843,851,859,867,875,546,554,562,570,578,586,826,834,842,850,858,866,1106,1114,1122,1130,1138,1146,817,825,833,841,849,857,1097,1105,1113,1121,1129,1137,1377,1385,1393,1401,1409,1417,1088,1096,1104,1112,1120,1128,1368,1376,1384,1392,1400,1408,1648,1656,1664,1672,1680,1688]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e32:Cached.points 2 32=p32:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v32:p32.all Norm.check=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem c32:CoreScan.checkConeAt 2 Quick.check (32:Fin 128)=true:=by
  rw [← Cached.all_points,e32,← Norm.all_eq]
  exact v32
def p33:List BarData.Vec:=decodeLocal (2,1,-18) 16 8 [2048,1921,1794,1667,1540,1937,1810,1683,1556,1429,1826,1699,1572,1445,1318,1715,1588,1461,1334,1207,1682,1555,1428,1301,1174,1571,1444,1317,1190,1063,1460,1333,1206,1079,952,1349,1222,1095,968,841,1316,1189,1062,935,808,1205,1078,951,824,697,1094,967,840,713,586,983,856,729,602,475,950,823,696,569,442,839,712,585,458,331,728,601,474,347,220,617,490,363,236,109]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e33:Cached.points 2 33=p33:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v33:p33.all Norm.check=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem c33:CoreScan.checkConeAt 2 Quick.check (33:Fin 128)=true:=by
  rw [← Cached.all_points,e33,← Norm.all_eq]
  exact v33
def p34:List BarData.Vec:=decodeLocal (3,1,-22) 16 4 [1152,1025,898,771,644,1089,962,835,708,581,1026,899,772,645,518,963,836,709,582,455,900,773,646,519,392,978,851,724,597,470,915,788,661,534,407,852,725,598,471,344,789,662,535,408,281,726,599,472,345,218,804,677,550,423,296,741,614,487,360,233,678,551,424,297,170,615,488,361,234,107,552,425,298,171,44]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e34:Cached.points 2 34=p34:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v34:p34.all Norm.check=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem c34:CoreScan.checkConeAt 2 Quick.check (34:Fin 128)=true:=by
  rw [← Cached.all_points,e34,← Norm.all_eq]
  exact v34
def p35:List BarData.Vec:=decodeLocal (-3,-17,1) 4 16 [59,111,163,55,107,159,51,103,155,47,99,151,43,95,147,39,91,143,118,170,222,114,166,218,110,162,214,106,158,210,102,154,206,98,150,202,177,229,281,173,225,277,169,221,273,165,217,269,161,213,265,157,209,261,236,288,340,232,284,336,228,280,332,224,276,328,220,272,324,216,268,320]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e35:Cached.points 2 35=p35:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v35:p35.all Norm.check=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem c35:CoreScan.checkConeAt 2 Quick.check (35:Fin 128)=true:=by
  rw [← Cached.all_points,e35,← Norm.all_eq]
  exact v35
def p36:List BarData.Vec:=decodeLocal (-14,-3,2) 16 4 [61,124,187,250,313,376,188,251,314,377,440,503,315,378,441,504,567,630,235,298,361,424,487,550,362,425,488,551,614,677,489,552,615,678,741,804,409,472,535,598,661,724,536,599,662,725,788,851,663,726,789,852,915,978,583,646,709,772,835,898,710,773,836,899,962,1025,837,900,963,1026,1089,1152]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e36:Cached.points 2 36=p36:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v36:p36.all Norm.check=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem c36:CoreScan.checkConeAt 2 Quick.check (36:Fin 128)=true:=by
  rw [← Cached.all_points,e36,← Norm.all_eq]
  exact v36
def p37:List BarData.Vec:=decodeLocal (-4,1,3) 8 8 [4,68,132,196,260,324,139,203,267,331,395,459,274,338,402,466,530,594,409,473,537,601,665,729,544,608,672,736,800,864,204,268,332,396,460,524,339,403,467,531,595,659,474,538,602,666,730,794,609,673,737,801,865,929,744,808,872,936,1000,1064,404,468,532,596,660,724,539,603,667,731,795,859,674,738,802,866,930,994,809,873,937,1001,1065,1129,944,1008,1072,1136,1200,1264]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e37:Cached.points 2 37=p37:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v37:p37.all Norm.check=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem c37:CoreScan.checkConeAt 2 Quick.check (37:Fin 128)=true:=by
  rw [← Cached.all_points,e37,← Norm.all_eq]
  exact v37
def p38:List BarData.Vec:=decodeLocal (1,1,4) 4 4 [0,17,34,51,16,33,50,67,32,49,66,83,48,65,82,99,64,81,98,115,80,97,114,131,52,69,86,103,68,85,102,119,84,101,118,135,100,117,134,151,116,133,150,167,132,149,166,183,104,121,138,155,120,137,154,171,136,153,170,187,152,169,186,203,168,185,202,219,184,201,218,235]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e38:Cached.points 2 38=p38:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v38:p38.all Norm.check=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem c38:CoreScan.checkConeAt 2 Quick.check (38:Fin 128)=true:=by
  rw [← Cached.all_points,e38,← Norm.all_eq]
  exact v38
def p39:List BarData.Vec:=decodeLocal (1,-22,-16) 8 32 [3481,3217,2953,2689,2425,3201,2937,2673,2409,2145,2921,2657,2393,2129,1865,2641,2377,2113,1849,1585,2691,2427,2163,1899,1635,2411,2147,1883,1619,1355,2131,1867,1603,1339,1075,1851,1587,1323,1059,795,1901,1637,1373,1109,845,1621,1357,1093,829,565,1341,1077,813,549,285,1061,797,533,269,5,3209,2945,2681,2417,2929,2665,2401,2137,2649,2385,2121,1857,2419,2155,1891,1627,2139,1875,1611,1347,1859,1595,1331,1067,1629,1365,1101,837,1349,1085,821,557,1069,805,541,277,3744,3480,3216,2952,3464,3200,2936,2672,3184,2920,2656,2392,2904,2640,2376,2112,2954,2690,2426,2162,2674,2410,2146,1882,2394,2130,1866,1602,2114,1850,1586,1322,2164,1900,1636,1372,1884,1620,1356,1092,1604,1340,1076,812,1324,1060,796,532,3736,3472,3208,2944,2680,3456,3192,2928,2664,2400,3176,2912,2648,2384,2120,2946,2682,2418,2154,1890,2666,2402,2138,1874,1610,2386,2122,1858,1594,1330,2156,1892,1628,1364,1100,1876,1612,1348,1084,820,1596,1332,1068,804,540]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e39:Cached.points 2 39=p39:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v39:p39.all Norm.check=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem c39:CoreScan.checkConeAt 2 Quick.check (39:Fin 128)=true:=by
  rw [← Cached.all_points,e39,← Norm.all_eq]
  exact v39
def p40:List BarData.Vec:=decodeLocal (1,-26,-16) 16 32 [8064,7504,6944,6384,7521,6961,6401,5841,6978,6418,5858,5298,6435,5875,5315,4755,6482,5922,5362,4802,5939,5379,4819,4259,5396,4836,4276,3716,4853,4293,3733,3173,4900,4340,3780,3220,4357,3797,3237,2677,3814,3254,2694,2134,3271,2711,2151,1591,3318,2758,2198,1638,2775,2215,1655,1095,2232,1672,1112,552,1689,1129,569,9,7520,6960,6400,6977,6417,5857,6434,5874,5314,5891,5331,4771,5938,5378,4818,5395,4835,4275,4852,4292,3732,4309,3749,3189,4356,3796,3236,3813,3253,2693,3270,2710,2150,2727,2167,1607,6993,6433,5873,6450,5890,5330,5907,5347,4787,5364,4804,4244,5411,4851,4291,4868,4308,3748,4325,3765,3205,3782,3222,2662,3829,3269,2709,3286,2726,2166,2743,2183,1623,2200,1640,1080,7009,6449,5889,6466,5906,5346,5923,5363,4803,5380,4820,4260,5427,4867,4307,4884,4324,3764,4341,3781,3221,3798,3238,2678,3845,3285,2725,3302,2742,2182,2759,2199,1639,2216,1656,1096]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e40:Cached.points 2 40=p40:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v40:p40.all Norm.check=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem c40:CoreScan.checkConeAt 2 Quick.check (40:Fin 128)=true:=by
  rw [← Cached.all_points,e40,← Norm.all_eq]
  exact v40
def p41:List BarData.Vec:=decodeLocal (-32,2,2) 32 16 [572,2136,3700,5264,1114,2678,4242,5806,1656,3220,4784,6348,2198,3762,5326,6890,2740,4304,5868,7432,2200,3764,5328,6892,2742,4306,5870,7434,3284,4848,6412,7976,3826,5390,6954,8518,4368,5932,7496,9060,3828,5392,6956,8520,4370,5934,7498,9062,4912,6476,8040,9604,5454,7018,8582,10146,5996,7560,9124,10688,1625,3189,4753,2167,3731,5295,2709,4273,5837,3251,4815,6379,3253,4817,6381,3795,5359,6923,4337,5901,7465,4879,6443,8007,4881,6445,8009,5423,6987,8551,5965,7529,9093,6507,8071,9635,540,2104,3668,1082,2646,4210,1624,3188,4752,2166,3730,5294,2708,4272,5836,2168,3732,5296,2710,4274,5838,3252,4816,6380,3794,5358,6922,4336,5900,7464,3796,5360,6924,4338,5902,7466,4880,6444,8008,5422,6986,8550,5964,7528,9092,29,1593,3157,4721,571,2135,3699,5263,1113,2677,4241,5805,1655,3219,4783,6347,1657,3221,4785,6349,2199,3763,5327,6891,2741,4305,5869,7433,3283,4847,6411,7975,3285,4849,6413,7977,3827,5391,6955,8519,4369,5933,7497,9061,4911,6475,8039,9603]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e41:Cached.points 2 41=p41:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v41:p41.all Norm.check=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem c41:CoreScan.checkConeAt 2 Quick.check (41:Fin 128)=true:=by
  rw [← Cached.all_points,e41,← Norm.all_eq]
  exact v41
def p42:List BarData.Vec:=decodeLocal (-32,1,2) 32 16 [30,1084,2138,3192,1594,2648,3702,4756,3158,4212,5266,6320,4722,5776,6830,7884,1658,2712,3766,4820,3222,4276,5330,6384,4786,5840,6894,7948,6350,7404,8458,9512,3286,4340,5394,6448,4850,5904,6958,8012,6414,7468,8522,9576,7978,9032,10086,11140,4914,5968,7022,8076,6478,7532,8586,9640,8042,9096,10150,11204,9606,10660,11714,12768,1083,2137,3191,4245,2647,3701,4755,5809,4211,5265,6319,7373,2711,3765,4819,5873,4275,5329,6383,7437,5839,6893,7947,9001,4339,5393,6447,7501,5903,6957,8011,9065,7467,8521,9575,10629,1626,2680,3734,4788,3190,4244,5298,6352,4754,5808,6862,7916,3254,4308,5362,6416,4818,5872,6926,7980,6382,7436,8490,9544,4882,5936,6990,8044,6446,7500,8554,9608,8010,9064,10118,11172,1115,2169,3223,4277,2679,3733,4787,5841,4243,5297,6351,7405,2743,3797,4851,5905,4307,5361,6415,7469,5871,6925,7979,9033,4371,5425,6479,7533,5935,6989,8043,9097,7499,8553,9607,10661]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e42:Cached.points 2 42=p42:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v42:p42.all Norm.check=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem c42:CoreScan.checkConeAt 2 Quick.check (42:Fin 128)=true:=by
  rw [← Cached.all_points,e42,← Norm.all_eq]
  exact v42
def p43:List BarData.Vec:=decodeLocal (-32,3,2) 32 32 [2168,3222,4276,5330,6384,3284,4338,5392,6446,7500,4400,5454,6508,7562,8616,5332,6386,7440,8494,9548,6448,7502,8556,9610,10664,7564,8618,9672,10726,11780,8496,9550,10604,11658,12712,9612,10666,11720,12774,13828,10728,11782,12836,13890,14944,2137,3191,4245,5299,3253,4307,5361,6415,4369,5423,6477,7531,5301,6355,7409,8463,6417,7471,8525,9579,7533,8587,9641,10695,8465,9519,10573,11627,9581,10635,11689,12743,10697,11751,12805,13859,1113,2167,3221,4275,2229,3283,4337,5391,3345,4399,5453,6507,4277,5331,6385,7439,5393,6447,7501,8555,6509,7563,8617,9671,7441,8495,9549,10603,8557,9611,10665,11719,9673,10727,11781,12835,28,1082,2136,3190,4244,1144,2198,3252,4306,5360,2260,3314,4368,5422,6476,3192,4246,5300,6354,7408,4308,5362,6416,7470,8524,5424,6478,7532,8586,9640,6356,7410,8464,9518,10572,7472,8526,9580,10634,11688,8588,9642,10696,11750,12804]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e43:Cached.points 2 43=p43:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v43:p43.all Norm.check=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem c43:CoreScan.checkConeAt 2 Quick.check (43:Fin 128)=true:=by
  rw [← Cached.all_points,e43,← Norm.all_eq]
  exact v43
def p44:List BarData.Vec:=decodeLocal (-32,2,1) 32 32 [30,1146,2262,3378,1116,2232,3348,4464,2202,3318,4434,5550,3288,4404,5520,6636,3194,4310,5426,6542,4280,5396,6512,7628,5366,6482,7598,8714,6452,7568,8684,9800,6358,7474,8590,9706,7444,8560,9676,10792,8530,9646,10762,11878,9616,10732,11848,12964,9522,10638,11754,12870,10608,11724,12840,13956,11694,12810,13926,15042,12780,13896,15012,16128,1115,2231,3347,2201,3317,4433,3287,4403,5519,4373,5489,6605,4279,5395,6511,5365,6481,7597,6451,7567,8683,7537,8653,9769,7443,8559,9675,8529,9645,10761,9615,10731,11847,10701,11817,12933,2170,3286,4402,3256,4372,5488,4342,5458,6574,5428,6544,7660,5334,6450,7566,6420,7536,8652,7506,8622,9738,8592,9708,10824,8498,9614,10730,9584,10700,11816,10670,11786,12902,11756,12872,13988,2139,3255,4371,3225,4341,5457,4311,5427,6543,5397,6513,7629,5303,6419,7535,6389,7505,8621,7475,8591,9707,8561,9677,10793,8467,9583,10699,9553,10669,11785,10639,11755,12871,11725,12841,13957]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e44:Cached.points 2 44=p44:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v44:p44.all Norm.check=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem c44:CoreScan.checkConeAt 2 Quick.check (44:Fin 128)=true:=by
  rw [← Cached.all_points,e44,← Norm.all_eq]
  exact v44
def p45:List BarData.Vec:=decodeLocal (-25,1,1) 32 32 [24,1079,2134,3189,4244,2102,3157,4212,5267,6322,4180,5235,6290,7345,8400,6258,7313,8368,9423,10478,8336,9391,10446,11501,12556,3188,4243,5298,6353,7408,5266,6321,7376,8431,9486,7344,8399,9454,10509,11564,9422,10477,11532,12587,13642,11500,12555,13610,14665,15720,6352,7407,8462,9517,10572,8430,9485,10540,11595,12650,10508,11563,12618,13673,14728,12586,13641,14696,15751,16806,14664,15719,16774,17829,18884,9516,10571,11626,12681,13736,11594,12649,13704,14759,15814,13672,14727,15782,16837,17892,15750,16805,17860,18915,19970,17828,18883,19938,20993,22048]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e45:Cached.points 2 45=p45:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v45:p45.all Norm.check=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem c45:CoreScan.checkConeAt 2 Quick.check (45:Fin 128)=true:=by
  rw [← Cached.all_points,e45,← Norm.all_eq]
  exact v45
def p46:List BarData.Vec:=decodeLocal (-6,-16,-10) 8 16 [1278,1126,974,822,1142,990,838,686,1006,854,702,550,870,718,566,414,1140,988,836,684,1004,852,700,548,868,716,564,412,732,580,428,276,1002,850,698,546,866,714,562,410,730,578,426,274,594,442,290,138,864,712,560,408,728,576,424,272,592,440,288,136,456,304,152,0,1270,1118,966,1134,982,830,998,846,694,862,710,558,1132,980,828,996,844,692,860,708,556,724,572,420,994,842,690,858,706,554,722,570,418,586,434,282,856,704,552,720,568,416,584,432,280,448,296,144,1133,981,829,997,845,693,861,709,557,725,573,421,995,843,691,859,707,555,723,571,419,587,435,283,857,705,553,721,569,417,585,433,281,449,297,145,1277,1125,973,821,1141,989,837,685,1005,853,701,549,869,717,565,413,1139,987,835,683,1003,851,699,547,867,715,563,411,731,579,427,275,1001,849,697,545,865,713,561,409,729,577,425,273,593,441,289,137]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e46:Cached.points 2 46=p46:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v46:p46.all Norm.check=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem c46:CoreScan.checkConeAt 2 Quick.check (46:Fin 128)=true:=by
  rw [← Cached.all_points,e46,← Norm.all_eq]
  exact v46
def p47:List BarData.Vec:=decodeLocal (-10,-16,-6) 16 16 [1498,1481,1464,1447,1430,1194,1177,1160,1143,1126,890,873,856,839,822,1224,1207,1190,1173,1156,920,903,886,869,852,616,599,582,565,548,950,933,916,899,882,646,629,612,595,578,342,325,308,291,274,676,659,642,625,608,372,355,338,321,304,68,51,34,17,0,1497,1480,1463,1446,1193,1176,1159,1142,889,872,855,838,1223,1206,1189,1172,919,902,885,868,615,598,581,564,949,932,915,898,645,628,611,594,341,324,307,290,1513,1496,1479,1462,1445,1209,1192,1175,1158,1141,905,888,871,854,837,1239,1222,1205,1188,1171,935,918,901,884,867,631,614,597,580,563,965,948,931,914,897,661,644,627,610,593,357,340,323,306,289,1512,1495,1478,1461,1208,1191,1174,1157,904,887,870,853,1238,1221,1204,1187,934,917,900,883,630,613,596,579,964,947,930,913,660,643,626,609,356,339,322,305]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e47:Cached.points 2 47=p47:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v47:p47.all Norm.check=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem c47:CoreScan.checkConeAt 2 Quick.check (47:Fin 128)=true:=by
  rw [← Cached.all_points,e47,← Norm.all_eq]
  exact v47
def p48:List BarData.Vec:=decodeLocal (1,-16,-22) 8 16 [2145,2009,1873,1737,1601,1739,1603,1467,1331,1195,1333,1197,1061,925,789,1753,1617,1481,1345,1209,1347,1211,1075,939,803,941,805,669,533,397,1361,1225,1089,953,817,955,819,683,547,411,549,413,277,141,5,2280,2144,2008,1872,1874,1738,1602,1466,1468,1332,1196,1060,1888,1752,1616,1480,1482,1346,1210,1074,1076,940,804,668,1496,1360,1224,1088,1090,954,818,682,684,548,412,276,2273,2137,2001,1865,1867,1731,1595,1459,1461,1325,1189,1053,1881,1745,1609,1473,1475,1339,1203,1067,1069,933,797,661,1489,1353,1217,1081,1083,947,811,675,677,541,405,269,2544,2408,2272,2136,2000,2138,2002,1866,1730,1594,1732,1596,1460,1324,1188,2152,2016,1880,1744,1608,1746,1610,1474,1338,1202,1340,1204,1068,932,796,1760,1624,1488,1352,1216,1354,1218,1082,946,810,948,812,676,540,404]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e48:Cached.points 2 48=p48:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v48:p48.all Norm.check=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem c48:CoreScan.checkConeAt 2 Quick.check (48:Fin 128)=true:=by
  rw [← Cached.all_points,e48,← Norm.all_eq]
  exact v48
def p49:List BarData.Vec:=decodeLocal (1,-16,-26) 16 16 [6384,5570,4756,3942,5857,5043,4229,3415,5330,4516,3702,2888,4803,3989,3175,2361,5600,4786,3972,3158,5073,4259,3445,2631,4546,3732,2918,2104,4019,3205,2391,1577,4816,4002,3188,2374,4289,3475,2661,1847,3762,2948,2134,1320,3235,2421,1607,793,4032,3218,2404,1590,3505,2691,1877,1063,2978,2164,1350,536,2451,1637,823,9,5841,5027,4213,5314,4500,3686,4787,3973,3159,4260,3446,2632,5057,4243,3429,4530,3716,2902,4003,3189,2375,3476,2662,1848,4273,3459,2645,3746,2932,2118,3219,2405,1591,2692,1878,1064,5585,4771,3957,5058,4244,3430,4531,3717,2903,4004,3190,2376,4801,3987,3173,4274,3460,2646,3747,2933,2119,3220,2406,1592,4017,3203,2389,3490,2676,1862,2963,2149,1335,2436,1622,808,5856,5042,4228,5329,4515,3701,4802,3988,3174,4275,3461,2647,5072,4258,3444,4545,3731,2917,4018,3204,2390,3491,2677,1863,4288,3474,2660,3761,2947,2133,3234,2420,1606,2707,1893,1079]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e49:Cached.points 2 49=p49:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v49:p49.all Norm.check=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem c49:CoreScan.checkConeAt 2 Quick.check (49:Fin 128)=true:=by
  rw [← Cached.all_points,e49,← Norm.all_eq]
  exact v49
def p50:List BarData.Vec:=decodeLocal (-6,-10,-16) 8 16 [1606,1468,1330,1192,1470,1332,1194,1056,1334,1196,1058,920,1198,1060,922,784,1214,1076,938,800,1078,940,802,664,942,804,666,528,806,668,530,392,822,684,546,408,686,548,410,272,550,412,274,136,414,276,138,0,1605,1467,1329,1469,1331,1193,1333,1195,1057,1197,1059,921,1213,1075,937,1077,939,801,941,803,665,805,667,529,821,683,545,685,547,409,549,411,273,413,275,137,1733,1595,1457,1597,1459,1321,1461,1323,1185,1325,1187,1049,1341,1203,1065,1205,1067,929,1069,931,793,933,795,657,949,811,673,813,675,537,677,539,401,541,403,265,1870,1732,1594,1456,1734,1596,1458,1320,1598,1460,1322,1184,1462,1324,1186,1048,1478,1340,1202,1064,1342,1204,1066,928,1206,1068,930,792,1070,932,794,656,1086,948,810,672,950,812,674,536,814,676,538,400,678,540,402,264]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e50:Cached.points 2 50=p50:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v50:p50.all Norm.check=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem c50:CoreScan.checkConeAt 2 Quick.check (50:Fin 128)=true:=by
  rw [← Cached.all_points,e50,← Norm.all_eq]
  exact v50
def p51:List BarData.Vec:=decodeLocal (-10,-6,-16) 16 8 [1754,1625,1496,1367,1238,1608,1479,1350,1221,1092,1462,1333,1204,1075,946,1316,1187,1058,929,800,1354,1225,1096,967,838,1208,1079,950,821,692,1062,933,804,675,546,916,787,658,529,400,954,825,696,567,438,808,679,550,421,292,662,533,404,275,146,516,387,258,129,0,1880,1751,1622,1493,1734,1605,1476,1347,1588,1459,1330,1201,1480,1351,1222,1093,1334,1205,1076,947,1188,1059,930,801,1080,951,822,693,934,805,676,547,788,659,530,401,1881,1752,1623,1494,1365,1735,1606,1477,1348,1219,1589,1460,1331,1202,1073,1481,1352,1223,1094,965,1335,1206,1077,948,819,1189,1060,931,802,673,1081,952,823,694,565,935,806,677,548,419,789,660,531,402,273,1753,1624,1495,1366,1607,1478,1349,1220,1461,1332,1203,1074,1353,1224,1095,966,1207,1078,949,820,1061,932,803,674,953,824,695,566,807,678,549,420,661,532,403,274]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e51:Cached.points 2 51=p51:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v51:p51.all Norm.check=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem c51:CoreScan.checkConeAt 2 Quick.check (51:Fin 128)=true:=by
  rw [← Cached.all_points,e51,← Norm.all_eq]
  exact v51
def p52:List BarData.Vec:=decodeLocal (2,-22,-16) 32 32 [16032,14978,13924,12870,12868,11814,10760,9706,9704,8650,7596,6542,6540,5486,4432,3378,14916,13862,12808,11754,11752,10698,9644,8590,8588,7534,6480,5426,5424,4370,3316,2262,13800,12746,11692,10638,10636,9582,8528,7474,7472,6418,5364,4310,4308,3254,2200,1146,12684,11630,10576,9522,9520,8466,7412,6358,6356,5302,4248,3194,3192,2138,1084,30,14977,13923,12869,11815,11813,10759,9705,8651,8649,7595,6541,5487,13861,12807,11753,10699,10697,9643,8589,7535,7533,6479,5425,4371,12745,11691,10637,9583,9581,8527,7473,6419,6417,5363,4309,3255,11629,10575,9521,8467,8465,7411,6357,5303,5301,4247,3193,2139,16001,14947,13893,12839,12837,11783,10729,9675,9673,8619,7565,6511,6509,5455,4401,3347,14885,13831,12777,11723,11721,10667,9613,8559,8557,7503,6449,5395,5393,4339,3285,2231,13769,12715,11661,10607,10605,9551,8497,7443,7441,6387,5333,4279,4277,3223,2169,1115,13892,12838,11784,10730,10728,9674,8620,7566,7564,6510,5456,4402,12776,11722,10668,9614,9612,8558,7504,6450,6448,5394,4340,3286,11660,10606,9552,8498,8496,7442,6388,5334,5332,4278,3224,2170]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e52:Cached.points 2 52=p52:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v52:p52.all Norm.check=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem c52:CoreScan.checkConeAt 2 Quick.check (52:Fin 128)=true:=by
  rw [← Cached.all_points,e52,← Norm.all_eq]
  exact v52
def p53:List BarData.Vec:=decodeLocal (4,-26,-16) 32 32 [12932,9768,6604,11846,8682,5518,10760,7596,4432,9674,6510,3346,8588,5424,2260,11816,8652,5488,10730,7566,4402,9644,6480,3316,8558,5394,2230,7472,4308,1144,10700,7536,4372,9614,6450,3286,8528,5364,2200,7442,4278,1114,6356,3192,28,14017,10853,7689,12931,9767,6603,11845,8681,5517,10759,7595,4431,12901,9737,6573,11815,8651,5487,10729,7565,4401,9643,6479,3315,11785,8621,5457,10699,7535,4371,9613,6449,3285,8527,5363,2199,15072,11908,8744,13986,10822,7658,12900,9736,6572,11814,8650,5486,10728,7564,4400,13956,10792,7628,12870,9706,6542,11784,8620,5456,10698,7534,4370,9612,6448,3284,12840,9676,6512,11754,8590,5426,10668,7504,4340,9582,6418,3254,8496,5332,2168,15041,11877,8713,13955,10791,7627,12869,9705,6541,11783,8619,5455,13925,10761,7597,12839,9675,6511,11753,8589,5425,10667,7503,4339,12809,9645,6481,11723,8559,5395,10637,7473,4309,9551,6387,3223]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e53:Cached.points 2 53=p53:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v53:p53.all Norm.check=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem c53:CoreScan.checkConeAt 2 Quick.check (53:Fin 128)=true:=by
  rw [← Cached.all_points,e53,← Norm.all_eq]
  exact v53
def p54:List BarData.Vec:=decodeLocal (5,-16,-6) 32 16 [3009,2979,2949,2919,2469,2439,2409,2379,1929,1899,1869,1839,2405,2375,2345,2315,1865,1835,1805,1775,1325,1295,1265,1235,1801,1771,1741,1711,1261,1231,1201,1171,721,691,661,631,1197,1167,1137,1107,657,627,597,567,117,87,57,27,3008,2978,2948,2918,2468,2438,2408,2378,1928,1898,1868,1838,2404,2374,2344,2314,1864,1834,1804,1774,1324,1294,1264,1234,1800,1770,1740,1710,1260,1230,1200,1170,720,690,660,630,2977,2947,2917,2887,2437,2407,2377,2347,1897,1867,1837,1807,2373,2343,2313,2283,1833,1803,1773,1743,1293,1263,1233,1203,1769,1739,1709,1679,1229,1199,1169,1139,689,659,629,599,2976,2946,2916,2886,2436,2406,2376,2346,1896,1866,1836,1806,2372,2342,2312,2282,1832,1802,1772,1742,1292,1262,1232,1202,1768,1738,1708,1678,1228,1198,1168,1138,688,658,628,598]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e54:Cached.points 2 54=p54:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v54:p54.all Norm.check=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem c54:CoreScan.checkConeAt 2 Quick.check (54:Fin 128)=true:=by
  rw [← Cached.all_points,e54,← Norm.all_eq]
  exact v54
def p55:List BarData.Vec:=decodeLocal (3,-16,-10) 32 16 [5089,4549,4009,4547,4007,3467,4005,3465,2925,3463,2923,2383,2921,2381,1841,4485,3945,3405,3943,3403,2863,3401,2861,2321,2859,2319,1779,2317,1777,1237,3881,3341,2801,3339,2799,2259,2797,2257,1717,2255,1715,1175,1713,1173,633,3277,2737,2197,2735,2195,1655,2193,1653,1113,1651,1111,571,1109,569,29,5088,4548,4008,4546,4006,3466,4004,3464,2924,3462,2922,2382,4484,3944,3404,3942,3402,2862,3400,2860,2320,2858,2318,1778,3880,3340,2800,3338,2798,2258,2796,2256,1716,2254,1714,1174,3276,2736,2196,2734,2194,1654,2192,1652,1112,1650,1110,570,5057,4517,3977,4515,3975,3435,3973,3433,2893,3431,2891,2351,2889,2349,1809,4453,3913,3373,3911,3371,2831,3369,2829,2289,2827,2287,1747,2285,1745,1205,3849,3309,2769,3307,2767,2227,2765,2225,1685,2223,1683,1143,1681,1141,601,4516,3976,3436,3974,3434,2894,3432,2892,2352,2890,2350,1810,3912,3372,2832,3370,2830,2290,2828,2288,1748,2286,1746,1206,3308,2768,2228,2766,2226,1686,2224,1684,1144,1682,1142,602]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e55:Cached.points 2 55=p55:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v55:p55.all Norm.check=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem c55:CoreScan.checkConeAt 2 Quick.check (55:Fin 128)=true:=by
  rw [← Cached.all_points,e55,← Norm.all_eq]
  exact v55
def p56:List BarData.Vec:=decodeLocal (2,-18,-3) 32 32 [3616,3585,3554,3523,3492,3461,3586,3555,3524,3493,3462,3431,3556,3525,3494,3463,3432,3401,3526,3495,3464,3433,3402,3371,2500,2469,2438,2407,2376,2345,2470,2439,2408,2377,2346,2315,2440,2409,2378,2347,2316,2285,2410,2379,2348,2317,2286,2255,1384,1353,1322,1291,1260,1229,1354,1323,1292,1261,1230,1199,1324,1293,1262,1231,1200,1169,1294,1263,1232,1201,1170,1139,268,237,206,175,144,113,238,207,176,145,114,83,208,177,146,115,84,53,178,147,116,85,54,23]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e56:Cached.points 2 56=p56:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v56:p56.all Norm.check=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem c56:CoreScan.checkConeAt 2 Quick.check (56:Fin 128)=true:=by
  rw [← Cached.all_points,e56,← Norm.all_eq]
  exact v56
def p57:List BarData.Vec:=decodeLocal (2,-22,-8) 16 32 [3904,3362,2820,2278,3361,2819,2277,1735,2818,2276,1734,1192,2275,1733,1191,649,1732,1190,648,106,3873,3331,2789,2247,3330,2788,2246,1704,2787,2245,1703,1161,2244,1702,1160,618,1701,1159,617,75,3842,3300,2758,2216,3299,2757,2215,1673,2756,2214,1672,1130,2213,1671,1129,587,1670,1128,586,44,3811,3269,2727,2185,3268,2726,2184,1642,2725,2183,1641,1099,2182,1640,1098,556,1639,1097,555,13,3888,3346,2804,2262,3345,2803,2261,1719,2802,2260,1718,1176,2259,1717,1175,633,3857,3315,2773,2231,3314,2772,2230,1688,2771,2229,1687,1145,2228,1686,1144,602,3826,3284,2742,2200,3283,2741,2199,1657,2740,2198,1656,1114,2197,1655,1113,571]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e57:Cached.points 2 57=p57:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v57:p57.all Norm.check=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem c57:CoreScan.checkConeAt 2 Quick.check (57:Fin 128)=true:=by
  rw [← Cached.all_points,e57,← Norm.all_eq]
  exact v57
def p58:List BarData.Vec:=decodeLocal (2,-4,1) 16 8 [64,50,36,22,8,193,179,165,151,137,322,308,294,280,266,451,437,423,409,395,65,51,37,23,9,194,180,166,152,138,323,309,295,281,267,452,438,424,410,396,66,52,38,24,10,195,181,167,153,139,324,310,296,282,268,453,439,425,411,397,67,53,39,25,11,196,182,168,154,140,325,311,297,283,269,454,440,426,412,398,68,54,40,26,12,197,183,169,155,141,326,312,298,284,270,455,441,427,413,399]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e58:Cached.points 2 58=p58:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v58:p58.all Norm.check=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem c58:CoreScan.checkConeAt 2 Quick.check (58:Fin 128)=true:=by
  rw [← Cached.all_points,e58,← Norm.all_eq]
  exact v58
def p59:List BarData.Vec:=decodeLocal (3,1,1) 16 4 [0,65,130,195,260,82,147,212,277,342,164,229,294,359,424,1,66,131,196,261,83,148,213,278,343,165,230,295,360,425,2,67,132,197,262,84,149,214,279,344,166,231,296,361,426,3,68,133,198,263,85,150,215,280,345,167,232,297,362,427,4,69,134,199,264,86,151,216,281,346,168,233,298,363,428]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e59:Cached.points 2 59=p59:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v59:p59.all Norm.check=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem c59:CoreScan.checkConeAt 2 Quick.check (59:Fin 128)=true:=by
  rw [← Cached.all_points,e59,← Norm.all_eq]
  exact v59
def p60:List BarData.Vec:=decodeLocal (2,-13,-21) 16 16 [5056,4529,4002,3475,2948,4785,4258,3731,3204,2677,4514,3987,3460,2933,2406,4243,3716,3189,2662,2135,3972,3445,2918,2391,1864,3701,3174,2647,2120,1593,4530,4003,3476,2949,2422,4259,3732,3205,2678,2151,3988,3461,2934,2407,1880,3717,3190,2663,2136,1609,3446,2919,2392,1865,1338,3175,2648,2121,1594,1067,4004,3477,2950,2423,1896,3733,3206,2679,2152,1625,3462,2935,2408,1881,1354,3191,2664,2137,1610,1083,2920,2393,1866,1339,812,2649,2122,1595,1068,541,3478,2951,2424,1897,1370,3207,2680,2153,1626,1099,2936,2409,1882,1355,828,2665,2138,1611,1084,557,2394,1867,1340,813,286,2123,1596,1069,542,15]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e60:Cached.points 2 60=p60:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v60:p60.all Norm.check=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem c60:CoreScan.checkConeAt 2 Quick.check (60:Fin 128)=true:=by
  rw [← Cached.all_points,e60,← Norm.all_eq]
  exact v60
def p61:List BarData.Vec:=decodeLocal (6,-18,-22) 32 16 [9152,8609,8066,7523,6980,6437,7524,6981,6438,5895,5352,4809,5896,5353,4810,4267,3724,3181,8098,7555,7012,6469,5926,5383,6470,5927,5384,4841,4298,3755,4842,4299,3756,3213,2670,2127,7044,6501,5958,5415,4872,4329,5416,4873,4330,3787,3244,2701,3788,3245,2702,2159,1616,1073,5990,5447,4904,4361,3818,3275,4362,3819,3276,2733,2190,1647,2734,2191,1648,1105,562,19]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e61:Cached.points 2 61=p61:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v61:p61.all Norm.check=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem c61:CoreScan.checkConeAt 2 Quick.check (61:Fin 128)=true:=by
  rw [← Cached.all_points,e61,← Norm.all_eq]
  exact v61
def p62:List BarData.Vec:=decodeLocal (-3,1,-17) 4 8 [451,422,393,364,419,390,361,332,387,358,329,300,355,326,297,268,323,294,265,236,291,262,233,204,359,330,301,272,327,298,269,240,295,266,237,208,263,234,205,176,231,202,173,144,199,170,141,112,267,238,209,180,235,206,177,148,203,174,145,116,171,142,113,84,139,110,81,52,107,78,49,20]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e62:Cached.points 2 62=p62:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v62:p62.all Norm.check=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem c62:CoreScan.checkConeAt 2 Quick.check (62:Fin 128)=true:=by
  rw [← Cached.all_points,e62,← Norm.all_eq]
  exact v62
def p63:List BarData.Vec:=decodeLocal (1,2,1) 4 16 [0,76,152,228,5,81,157,233,10,86,162,238,68,144,220,296,73,149,225,301,78,154,230,306,136,212,288,364,141,217,293,369,146,222,298,374,204,280,356,432,209,285,361,437,214,290,366,442,4,80,156,9,85,161,14,90,166,72,148,224,77,153,229,82,158,234,140,216,292,145,221,297,150,226,302,208,284,360,213,289,365,218,294,370]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e63:Cached.points 2 63=p63:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v63:p63.all Norm.check=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem c63:CoreScan.checkConeAt 2 Quick.check (63:Fin 128)=true:=by
  rw [← Cached.all_points,e63,← Norm.all_eq]
  exact v63
def p64:List BarData.Vec:=decodeLocal (2,2,1) 8 16 [1,10,19,139,148,157,277,286,295,137,146,155,275,284,293,413,422,431,273,282,291,411,420,429,549,558,567,409,418,427,547,556,565,685,694,703,545,554,563,683,692,701,821,830,839,0,9,18,138,147,156,276,285,294,136,145,154,274,283,292,412,421,430,272,281,290,410,419,428,548,557,566,408,417,426,546,555,564,684,693,702]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e64:Cached.points 2 64=p64:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v64:p64.all Norm.check=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem c64:CoreScan.checkConeAt 2 Quick.check (64:Fin 128)=true:=by
  rw [← Cached.all_points,e64,← Norm.all_eq]
  exact v64
def p65:List BarData.Vec:=decodeLocal (-25,4,1) 32 16 [20,624,1228,50,654,1258,80,684,1288,110,714,1318,140,744,1348,51,655,1259,81,685,1289,111,715,1319,141,745,1349,171,775,1379,82,686,1290,112,716,1320,142,746,1350,172,776,1380,202,806,1410,113,717,1321,143,747,1351,173,777,1381,203,807,1411,233,837,1441,144,748,1352,174,778,1382,204,808,1412,234,838,1442,264,868,1472]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e65:Cached.points 2 65=p65:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v65:p65.all Norm.check=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem c65:CoreScan.checkConeAt 2 Quick.check (65:Fin 128)=true:=by
  rw [← Cached.all_points,e65,← Norm.all_eq]
  exact v65
def p66:List BarData.Vec:=decodeLocal (-16,1,-3) 16 16 [783,797,811,825,839,542,556,570,584,598,301,315,329,343,357,60,74,88,102,116,798,812,826,840,854,557,571,585,599,613,316,330,344,358,372,75,89,103,117,131,813,827,841,855,869,572,586,600,614,628,331,345,359,373,387,90,104,118,132,146,828,842,856,870,884,587,601,615,629,643,346,360,374,388,402,105,119,133,147,161,843,857,871,885,899,602,616,630,644,658,361,375,389,403,417,120,134,148,162,176]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e66:Cached.points 2 66=p66:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v66:p66.all Norm.check=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem c66:CoreScan.checkConeAt 2 Quick.check (66:Fin 128)=true:=by
  rw [← Cached.all_points,e66,← Norm.all_eq]
  exact v66
def p67:List BarData.Vec:=decodeLocal (-16,4,1) 16 16 [13,299,585,871,28,314,600,886,43,329,615,901,58,344,630,916,73,359,645,931,88,374,660,946,44,330,616,902,59,345,631,917,74,360,646,932,89,375,661,947,104,390,676,962,119,405,691,977,75,361,647,933,90,376,662,948,105,391,677,963,120,406,692,978,135,421,707,993,150,436,722,1008]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e67:Cached.points 2 67=p67:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v67:p67.all Norm.check=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem c67:CoreScan.checkConeAt 2 Quick.check (67:Fin 128)=true:=by
  rw [← Cached.all_points,e67,← Norm.all_eq]
  exact v67
def p68:List BarData.Vec:=decodeLocal (-14,2,-3) 16 32 [1549,1564,1579,1594,1609,1624,1083,1098,1113,1128,1143,1158,617,632,647,662,677,692,151,166,181,196,211,226,1580,1595,1610,1625,1640,1655,1114,1129,1144,1159,1174,1189,648,663,678,693,708,723,182,197,212,227,242,257,1611,1626,1641,1656,1671,1686,1145,1160,1175,1190,1205,1220,679,694,709,724,739,754,213,228,243,258,273,288]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e68:Cached.points 2 68=p68:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v68:p68.all Norm.check=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem c68:CoreScan.checkConeAt 2 Quick.check (68:Fin 128)=true:=by
  rw [← Cached.all_points,e68,← Norm.all_eq]
  exact v68
def p69:List BarData.Vec:=decodeLocal (-15,-3,-7) 16 4 [446,364,282,200,381,299,217,135,316,234,152,70,251,169,87,5,445,363,281,199,380,298,216,134,315,233,151,69,250,168,86,4,444,362,280,198,379,297,215,133,314,232,150,68,249,167,85,3,443,361,279,197,378,296,214,132,313,231,149,67,248,166,84,2,442,360,278,196,377,295,213,131,312,230,148,66,247,165,83,1,441,359,277,195,376,294,212,130,311,229,147,65,246,164,82,0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e69:Cached.points 2 69=p69:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v69:p69.all Norm.check=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem c69:CoreScan.checkConeAt 2 Quick.check (69:Fin 128)=true:=by
  rw [← Cached.all_points,e69,← Norm.all_eq]
  exact v69
def p70:List BarData.Vec:=decodeLocal (-15,-7,-3) 16 8 [511,494,477,460,443,365,348,331,314,297,219,202,185,168,151,73,56,39,22,5,510,493,476,459,442,364,347,330,313,296,218,201,184,167,150,72,55,38,21,4,509,492,475,458,441,363,346,329,312,295,217,200,183,166,149,71,54,37,20,3,508,491,474,457,440,362,345,328,311,294,216,199,182,165,148,70,53,36,19,2,507,490,473,456,439,361,344,327,310,293,215,198,181,164,147,69,52,35,18,1,506,489,472,455,438,360,343,326,309,292,214,197,180,163,146,68,51,34,17,0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e70:Cached.points 2 70=p70:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v70:p70.all Norm.check=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem c70:CoreScan.checkConeAt 2 Quick.check (70:Fin 128)=true:=by
  rw [← Cached.all_points,e70,← Norm.all_eq]
  exact v70
def p71:List BarData.Vec:=decodeLocal (-17,-4,1) 16 8 [79,205,331,457,62,188,314,440,45,171,297,423,28,154,280,406,11,137,263,389,78,204,330,456,61,187,313,439,44,170,296,422,27,153,279,405,10,136,262,388,77,203,329,455,60,186,312,438,43,169,295,421,26,152,278,404,9,135,261,387,76,202,328,454,59,185,311,437,42,168,294,420,25,151,277,403,8,134,260,386,75,201,327,453,58,184,310,436,41,167,293,419,24,150,276,402,7,133,259,385,74,200,326,452,57,183,309,435,40,166,292,418,23,149,275,401,6,132,258,384]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e71:Cached.points 2 71=p71:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v71:p71.all Norm.check=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem c71:CoreScan.checkConeAt 2 Quick.check (71:Fin 128)=true:=by
  rw [← Cached.all_points,e71,← Norm.all_eq]
  exact v71
def p72:List BarData.Vec:=decodeLocal (-25,1,3) 32 8 [22,818,1614,2410,564,1360,2156,2952,1106,1902,2698,3494,1648,2444,3240,4036,277,1073,1869,2665,819,1615,2411,3207,1361,2157,2953,3749,1903,2699,3495,4291,532,1328,2124,2920,1074,1870,2666,3462,1616,2412,3208,4004,2158,2954,3750,4546,787,1583,2379,3175,1329,2125,2921,3717,1871,2667,3463,4259,2413,3209,4005,4801,1042,1838,2634,3430,1584,2380,3176,3972,2126,2922,3718,4514,2668,3464,4260,5056]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e72:Cached.points 2 72=p72:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v72:p72.all Norm.check=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem c72:CoreScan.checkConeAt 2 Quick.check (72:Fin 128)=true:=by
  rw [← Cached.all_points,e72,← Norm.all_eq]
  exact v72
def p73:List BarData.Vec:=decodeLocal (-25,1,4) 32 4 [20,146,272,398,524,432,558,684,810,936,844,970,1096,1222,1348,147,273,399,525,651,559,685,811,937,1063,971,1097,1223,1349,1475,274,400,526,652,778,686,812,938,1064,1190,1098,1224,1350,1476,1602,401,527,653,779,905,813,939,1065,1191,1317,1225,1351,1477,1603,1729,528,654,780,906,1032,940,1066,1192,1318,1444,1352,1478,1604,1730,1856]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e73:Cached.points 2 73=p73:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v73:p73.all Norm.check=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem c73:CoreScan.checkConeAt 2 Quick.check (73:Fin 128)=true:=by
  rw [← Cached.all_points,e73,← Norm.all_eq]
  exact v73
def p74:List BarData.Vec:=decodeLocal (-17,2,1) 32 32 [16,1071,2126,3181,4236,5291,1102,2157,3212,4267,5322,6377,2188,3243,4298,5353,6408,7463,3274,4329,5384,6439,7494,8549,4360,5415,6470,7525,8580,9635,1103,2158,3213,4268,5323,6378,2189,3244,4299,5354,6409,7464,3275,4330,5385,6440,7495,8550,4361,5416,6471,7526,8581,9636,5447,6502,7557,8612,9667,10722,2190,3245,4300,5355,6410,7465,3276,4331,5386,6441,7496,8551,4362,5417,6472,7527,8582,9637,5448,6503,7558,8613,9668,10723,6534,7589,8644,9699,10754,11809,3277,4332,5387,6442,7497,8552,4363,5418,6473,7528,8583,9638,5449,6504,7559,8614,9669,10724,6535,7590,8645,9700,10755,11810,7621,8676,9731,10786,11841,12896]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e74:Cached.points 2 74=p74:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v74:p74.all Norm.check=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem c74:CoreScan.checkConeAt 2 Quick.check (74:Fin 128)=true:=by
  rw [← Cached.all_points,e74,← Norm.all_eq]
  exact v74
def p75:List BarData.Vec:=decodeLocal (1,-19,-4) 8 32 [1160,1145,1130,889,874,859,618,603,588,347,332,317,76,61,46,1152,1137,1122,881,866,851,610,595,580,339,324,309,68,53,38,1144,1129,1114,873,858,843,602,587,572,331,316,301,60,45,30,1136,1121,1106,865,850,835,594,579,564,323,308,293,52,37,22,1128,1113,1098,857,842,827,586,571,556,315,300,285,44,29,14,1120,1105,1090,849,834,819,578,563,548,307,292,277,36,21,6]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e75:Cached.points 2 75=p75:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v75:p75.all Norm.check=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem c75:CoreScan.checkConeAt 2 Quick.check (75:Fin 128)=true:=by
  rw [← Cached.all_points,e75,← Norm.all_eq]
  exact v75
def p76:List BarData.Vec:=decodeLocal (1,-22,-7) 4 32 [844,709,574,439,704,569,434,299,564,429,294,159,424,289,154,19,840,705,570,435,700,565,430,295,560,425,290,155,420,285,150,15,836,701,566,431,696,561,426,291,556,421,286,151,416,281,146,11,832,697,562,427,692,557,422,287,552,417,282,147,412,277,142,7,828,693,558,423,688,553,418,283,548,413,278,143,408,273,138,3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e76:Cached.points 2 76=p76:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v76:p76.all Norm.check=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem c76:CoreScan.checkConeAt 2 Quick.check (76:Fin 128)=true:=by
  rw [← Cached.all_points,e76,← Norm.all_eq]
  exact v76
def p77:List BarData.Vec:=decodeLocal (1,-20,1) 4 16 [60,112,164,53,105,157,46,98,150,56,108,160,49,101,153,42,94,146,52,104,156,45,97,149,38,90,142,48,100,152,41,93,145,34,86,138,44,96,148,37,89,141,30,82,134,40,92,144,33,85,137,26,78,130]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e77:Cached.points 2 77=p77:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v77:p77.all Norm.check=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem c77:CoreScan.checkConeAt 2 Quick.check (77:Fin 128)=true:=by
  rw [← Cached.all_points,e77,← Norm.all_eq]
  exact v77
def p78:List BarData.Vec:=decodeLocal (-4,-18,-3) 8 32 [908,628,348,68,899,619,339,59,890,610,330,50,881,601,321,41,872,592,312,32,900,620,340,60,891,611,331,51,882,602,322,42,873,593,313,33,864,584,304,24,892,612,332,52,883,603,323,43,874,594,314,34,865,585,305,25,856,576,296,16,884,604,324,44,875,595,315,35,866,586,306,26,857,577,297,17,848,568,288,8,876,596,316,36,867,587,307,27,858,578,298,18,849,569,289,9,840,560,280,0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e78:Cached.points 2 78=p78:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v78:p78.all Norm.check=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem c78:CoreScan.checkConeAt 2 Quick.check (78:Fin 128)=true:=by
  rw [← Cached.all_points,e78,← Norm.all_eq]
  exact v78
def p79:List BarData.Vec:=decodeLocal (3,-3,-7) 32 4 [864,708,552,396,865,709,553,397,866,710,554,398,867,711,555,399,868,712,556,400,738,582,426,270,739,583,427,271,740,584,428,272,741,585,429,273,742,586,430,274,612,456,300,144,613,457,301,145,614,458,302,146,615,459,303,147,616,460,304,148,486,330,174,18,487,331,175,19,488,332,176,20,489,333,177,21,490,334,178,22]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e79:Cached.points 2 79=p79:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v79:p79.all Norm.check=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem c79:CoreScan.checkConeAt 2 Quick.check (79:Fin 128)=true:=by
  rw [← Cached.all_points,e79,← Norm.all_eq]
  exact v79
def p80:List BarData.Vec:=decodeLocal (2,1,-4) 16 4 [256,257,258,259,260,273,274,275,276,277,290,291,292,293,294,194,195,196,197,198,211,212,213,214,215,228,229,230,231,232,132,133,134,135,136,149,150,151,152,153,166,167,168,169,170,70,71,72,73,74,87,88,89,90,91,104,105,106,107,108,8,9,10,11,12,25,26,27,28,29,42,43,44,45,46]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e80:Cached.points 2 80=p80:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v80:p80.all Norm.check=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem c80:CoreScan.checkConeAt 2 Quick.check (80:Fin 128)=true:=by
  rw [← Cached.all_points,e80,← Norm.all_eq]
  exact v80
def p81:List BarData.Vec:=decodeLocal (2,1,-8) 16 8 [897,914,931,786,803,820,675,692,709,564,581,598,453,470,487,771,788,805,660,677,694,549,566,583,438,455,472,327,344,361,645,662,679,534,551,568,423,440,457,312,329,346,201,218,235,519,536,553,408,425,442,297,314,331,186,203,220,75,92,109,896,913,930,785,802,819,674,691,708,563,580,597,770,787,804,659,676,693,548,565,582,437,454,471,644,661,678,533,550,567,422,439,456,311,328,345,518,535,552,407,424,441,296,313,330,185,202,219]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e81:Cached.points 2 81=p81:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v81:p81.all Norm.check=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem c81:CoreScan.checkConeAt 2 Quick.check (81:Fin 128)=true:=by
  rw [← Cached.all_points,e81,← Norm.all_eq]
  exact v81
def p82:List BarData.Vec:=decodeLocal (3,1,-13) 16 4 [704,657,610,563,641,594,547,500,578,531,484,437,515,468,421,374,452,405,358,311,389,342,295,248,642,595,548,501,579,532,485,438,516,469,422,375,453,406,359,312,390,343,296,249,327,280,233,186,580,533,486,439,517,470,423,376,454,407,360,313,391,344,297,250,328,281,234,187,265,218,171,124,518,471,424,377,455,408,361,314,392,345,298,251,329,282,235,188,266,219,172,125,203,156,109,62]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e82:Cached.points 2 82=p82:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v82:p82.all Norm.check=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem c82:CoreScan.checkConeAt 2 Quick.check (82:Fin 128)=true:=by
  rw [← Cached.all_points,e82,← Norm.all_eq]
  exact v82
def p83:List BarData.Vec:=decodeLocal (-9,2,-10) 16 16 [2087,1877,1667,1846,1636,1426,1605,1395,1185,1364,1154,944,1847,1637,1427,1606,1396,1186,1365,1155,945,1124,914,704,1607,1397,1187,1366,1156,946,1125,915,705,884,674,464,1367,1157,947,1126,916,706,885,675,465,644,434,224,2312,2102,1892,2071,1861,1651,1830,1620,1410,1589,1379,1169,2072,1862,1652,1831,1621,1411,1590,1380,1170,1349,1139,929,1832,1622,1412,1591,1381,1171,1350,1140,930,1109,899,689,1592,1382,1172,1351,1141,931,1110,900,690,869,659,449]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e83:Cached.points 2 83=p83:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v83:p83.all Norm.check=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem c83:CoreScan.checkConeAt 2 Quick.check (83:Fin 128)=true:=by
  rw [← Cached.all_points,e83,← Norm.all_eq]
  exact v83
def p84:List BarData.Vec:=decodeLocal (-3,1,-16) 4 16 [963,902,841,780,775,714,653,592,587,526,465,404,399,338,277,216,903,842,781,720,715,654,593,532,527,466,405,344,339,278,217,156,843,782,721,660,655,594,533,472,467,406,345,284,279,218,157,96,783,722,661,600,595,534,473,412,407,346,285,224,219,158,97,36,899,838,777,716,711,650,589,528,523,462,401,340,839,778,717,656,651,590,529,468,463,402,341,280,779,718,657,596,591,530,469,408,403,342,281,220,719,658,597,536,531,470,409,348,343,282,221,160]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e84:Cached.points 2 84=p84:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v84:p84.all Norm.check=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem c84:CoreScan.checkConeAt 2 Quick.check (84:Fin 128)=true:=by
  rw [← Cached.all_points,e84,← Norm.all_eq]
  exact v84
def p85:List BarData.Vec:=decodeLocal (-3,2,-7) 4 32 [775,659,543,782,666,550,789,673,557,796,680,564,651,535,419,658,542,426,665,549,433,672,556,440,527,411,295,534,418,302,541,425,309,548,432,316,403,287,171,410,294,178,417,301,185,424,308,192,279,163,47,286,170,54,293,177,61,300,184,68,771,655,539,778,662,546,785,669,553,792,676,560,647,531,415,654,538,422,661,545,429,668,552,436,523,407,291,530,414,298,537,421,305,544,428,312,399,283,167,406,290,174,413,297,181,420,304,188]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e85:Cached.points 2 85=p85:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v85:p85.all Norm.check=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem c85:CoreScan.checkConeAt 2 Quick.check (85:Fin 128)=true:=by
  rw [← Cached.all_points,e85,← Norm.all_eq]
  exact v85
def p86:List BarData.Vec:=decodeLocal (-9,3,-7) 16 32 [3080,3111,3142,2614,2645,2676,2148,2179,2210,1682,1713,1744,2584,2615,2646,2118,2149,2180,1652,1683,1714,1186,1217,1248,2088,2119,2150,1622,1653,1684,1156,1187,1218,690,721,752,1592,1623,1654,1126,1157,1188,660,691,722,194,225,256,3095,3126,3157,2629,2660,2691,2163,2194,2225,2599,2630,2661,2133,2164,2195,1667,1698,1729,2103,2134,2165,1637,1668,1699,1171,1202,1233,1607,1638,1669,1141,1172,1203,675,706,737]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e86:Cached.points 2 86=p86:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v86:p86.all Norm.check=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem c86:CoreScan.checkConeAt 2 Quick.check (86:Fin 128)=true:=by
  rw [← Cached.all_points,e86,← Norm.all_eq]
  exact v86
def p87:List BarData.Vec:=decodeLocal (1,2,-16) 8 16 [1553,1449,1345,1433,1329,1225,1313,1209,1105,1193,1089,985,1073,969,865,1179,1075,971,1059,955,851,939,835,731,819,715,611,699,595,491,805,701,597,685,581,477,565,461,357,445,341,237,325,221,117,1545,1441,1337,1425,1321,1217,1305,1201,1097,1185,1081,977,1171,1067,963,1051,947,843,931,827,723,811,707,603,797,693,589,677,573,469,557,453,349,437,333,229,1792,1688,1584,1672,1568,1464,1552,1448,1344,1432,1328,1224,1312,1208,1104,1418,1314,1210,1298,1194,1090,1178,1074,970,1058,954,850,938,834,730,1044,940,836,924,820,716,804,700,596,684,580,476,564,460,356,1680,1576,1472,1560,1456,1352,1440,1336,1232,1320,1216,1112,1306,1202,1098,1186,1082,978,1066,962,858,946,842,738,932,828,724,812,708,604,692,588,484,572,468,364]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e87:Cached.points 2 87=p87:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v87:p87.all Norm.check=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem c87:CoreScan.checkConeAt 2 Quick.check (87:Fin 128)=true:=by
  rw [← Cached.all_points,e87,← Norm.all_eq]
  exact v87
def p88:List BarData.Vec:=decodeLocal (1,1,-16) 16 16 [3840,3601,3362,3123,3632,3393,3154,2915,3424,3185,2946,2707,3216,2977,2738,2499,3090,2851,2612,2373,2882,2643,2404,2165,2674,2435,2196,1957,2466,2227,1988,1749,2340,2101,1862,1623,2132,1893,1654,1415,1924,1685,1446,1207,1716,1477,1238,999,1590,1351,1112,873,1382,1143,904,665,1174,935,696,457,966,727,488,249,3616,3377,3138,2899,3408,3169,2930,2691,3200,2961,2722,2483,2866,2627,2388,2149,2658,2419,2180,1941,2450,2211,1972,1733,2116,1877,1638,1399,1908,1669,1430,1191,1700,1461,1222,983,3361,3122,2883,2644,3153,2914,2675,2436,2945,2706,2467,2228,2611,2372,2133,1894,2403,2164,1925,1686,2195,1956,1717,1478,1861,1622,1383,1144,1653,1414,1175,936,1445,1206,967,728,3345,3106,2867,2628,3137,2898,2659,2420,2929,2690,2451,2212,2595,2356,2117,1878,2387,2148,1909,1670,2179,1940,1701,1462,1845,1606,1367,1128,1637,1398,1159,920,1429,1190,951,712]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e88:Cached.points 2 88=p88:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v88:p88.all Norm.check=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem c88:CoreScan.checkConeAt 2 Quick.check (88:Fin 128)=true:=by
  rw [← Cached.all_points,e88,← Norm.all_eq]
  exact v88
def p89:List BarData.Vec:=decodeLocal (1,1,-22) 8 16 [2313,2193,2073,1953,1937,1817,1697,1577,1561,1441,1321,1201,1185,1065,945,825,1939,1819,1699,1579,1563,1443,1323,1203,1187,1067,947,827,811,691,571,451,1565,1445,1325,1205,1189,1069,949,829,813,693,573,453,437,317,197,77,2185,2065,1945,1825,1809,1689,1569,1449,1433,1313,1193,1073,1811,1691,1571,1451,1435,1315,1195,1075,1059,939,819,699,1437,1317,1197,1077,1061,941,821,701,685,565,445,325,2560,2440,2320,2200,2184,2064,1944,1824,1808,1688,1568,1448,1432,1312,1192,1072,2186,2066,1946,1826,1810,1690,1570,1450,1434,1314,1194,1074,1058,938,818,698,1812,1692,1572,1452,1436,1316,1196,1076,1060,940,820,700,684,564,444,324,2312,2192,2072,1952,1936,1816,1696,1576,1560,1440,1320,1200,1938,1818,1698,1578,1562,1442,1322,1202,1186,1066,946,826,1564,1444,1324,1204,1188,1068,948,828,812,692,572,452]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e89:Cached.points 2 89=p89:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v89:p89.all Norm.check=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem c89:CoreScan.checkConeAt 2 Quick.check (89:Fin 128)=true:=by
  rw [← Cached.all_points,e89,← Norm.all_eq]
  exact v89
def p90:List BarData.Vec:=decodeLocal (1,1,-26) 16 8 [2945,2577,2209,1841,2690,2322,1954,1586,2435,2067,1699,1331,2180,1812,1444,1076,1925,1557,1189,821,2579,2211,1843,1475,2324,1956,1588,1220,2069,1701,1333,965,1814,1446,1078,710,1559,1191,823,455,2213,1845,1477,1109,1958,1590,1222,854,1703,1335,967,599,1448,1080,712,344,1193,825,457,89,2816,2448,2080,2561,2193,1825,2306,1938,1570,2051,1683,1315,2450,2082,1714,2195,1827,1459,1940,1572,1204,1685,1317,949,2084,1716,1348,1829,1461,1093,1574,1206,838,1319,951,583,2944,2576,2208,2689,2321,1953,2434,2066,1698,2179,1811,1443,1924,1556,1188,2578,2210,1842,2323,1955,1587,2068,1700,1332,1813,1445,1077,1558,1190,822,2212,1844,1476,1957,1589,1221,1702,1334,966,1447,1079,711,1192,824,456,2817,2449,2081,2562,2194,1826,2307,1939,1571,2052,1684,1316,2451,2083,1715,2196,1828,1460,1941,1573,1205,1686,1318,950,2085,1717,1349,1830,1462,1094,1575,1207,839,1320,952,584]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e90:Cached.points 2 90=p90:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v90:p90.all Norm.check=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem c90:CoreScan.checkConeAt 2 Quick.check (90:Fin 128)=true:=by
  rw [← Cached.all_points,e90,← Norm.all_eq]
  exact v90
def p91:List BarData.Vec:=decodeLocal (-16,1,4) 16 4 [13,76,139,202,265,328,155,218,281,344,407,470,297,360,423,486,549,612,439,502,565,628,691,754,140,203,266,329,392,455,282,345,408,471,534,597,424,487,550,613,676,739,566,629,692,755,818,881,267,330,393,456,519,582,409,472,535,598,661,724,551,614,677,740,803,866,693,756,819,882,945,1008]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e91:Cached.points 2 91=p91:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v91:p91.all Norm.check=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem c91:CoreScan.checkConeAt 2 Quick.check (91:Fin 128)=true:=by
  rw [← Cached.all_points,e91,← Norm.all_eq]
  exact v91
def p92:List BarData.Vec:=decodeLocal (-3,-3,1) 4 4 [15,31,47,63,79,59,75,91,107,123,103,119,135,151,167,147,163,179,195,211,46,62,78,94,110,90,106,122,138,154,134,150,166,182,198,178,194,210,226,242,77,93,109,125,141,121,137,153,169,185,165,181,197,213,229,209,225,241,257,273,108,124,140,156,172,152,168,184,200,216,196,212,228,244,260,240,256,272,288,304]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e92:Cached.points 2 92=p92:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v92:p92.all Norm.check=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem c92:CoreScan.checkConeAt 2 Quick.check (92:Fin 128)=true:=by
  rw [← Cached.all_points,e92,← Norm.all_eq]
  exact v92
def p93:List BarData.Vec:=decodeLocal (-7,-12,1) 8 16 [86,78,70,62,54,77,69,61,53,45,68,60,52,44,36,59,51,43,35,27,50,42,34,26,18,205,197,189,181,173,196,188,180,172,164,187,179,171,163,155,178,170,162,154,146,169,161,153,145,137,324,316,308,300,292,315,307,299,291,283,306,298,290,282,274,297,289,281,273,265,288,280,272,264,256]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e93:Cached.points 2 93=p93:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v93:p93.all Norm.check=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem c93:CoreScan.checkConeAt 2 Quick.check (93:Fin 128)=true:=by
  rw [← Cached.all_points,e93,← Norm.all_eq]
  exact v93
def p94:List BarData.Vec:=decodeLocal (-15,-7,1) 16 8 [110,93,76,59,42,236,219,202,185,168,362,345,328,311,294,488,471,454,437,420,614,597,580,563,546,221,204,187,170,153,347,330,313,296,279,473,456,439,422,405,599,582,565,548,531,725,708,691,674,657,332,315,298,281,264,458,441,424,407,390,584,567,550,533,516,710,693,676,659,642,836,819,802,785,768,109,92,75,58,235,218,201,184,361,344,327,310,487,470,453,436,220,203,186,169,346,329,312,295,472,455,438,421,598,581,564,547,331,314,297,280,457,440,423,406,583,566,549,532,709,692,675,658]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e94:Cached.points 2 94=p94:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v94:p94.all Norm.check=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem c94:CoreScan.checkConeAt 2 Quick.check (94:Fin 128)=true:=by
  rw [← Cached.all_points,e94,← Norm.all_eq]
  exact v94
def p95:List BarData.Vec:=decodeLocal (-16,-3,1) 16 4 [63,125,187,249,311,126,188,250,312,374,189,251,313,375,437,252,314,376,438,500,315,377,439,501,563,110,172,234,296,358,173,235,297,359,421,236,298,360,422,484,299,361,423,485,547,362,424,486,548,610,157,219,281,343,405,220,282,344,406,468,283,345,407,469,531,346,408,470,532,594,409,471,533,595,657,204,266,328,390,452,267,329,391,453,515,330,392,454,516,578,393,455,517,579,641,456,518,580,642,704]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e95:Cached.points 2 95=p95:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v95:p95.all Norm.check=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem c95:CoreScan.checkConeAt 2 Quick.check (95:Fin 128)=true:=by
  rw [← Cached.all_points,e95,← Norm.all_eq]
  exact v95
def p96:List BarData.Vec:=decodeLocal (-32,2,1) 32 16 [602,1206,1810,1144,1748,2352,1686,2290,2894,2228,2832,3436,1142,1746,2350,1684,2288,2892,2226,2830,3434,2768,3372,3976,1682,2286,2890,2224,2828,3432,2766,3370,3974,3308,3912,4516,2222,2826,3430,2764,3368,3972,3306,3910,4514,3848,4452,5056,29,633,1237,571,1175,1779,1113,1717,2321,1655,2259,2863,569,1173,1777,1111,1715,2319,1653,2257,2861,2195,2799,3403,1109,1713,2317,1651,2255,2859,2193,2797,3401,2735,3339,3943,1649,2253,2857,2191,2795,3399,2733,3337,3941,3275,3879,4483,570,1174,1778,1112,1716,2320,1654,2258,2862,2196,2800,3404,1110,1714,2318,1652,2256,2860,2194,2798,3402,2736,3340,3944,1650,2254,2858,2192,2796,3400,2734,3338,3942,3276,3880,4484,601,1205,1809,1143,1747,2351,1685,2289,2893,2227,2831,3435,1141,1745,2349,1683,2287,2891,2225,2829,3433,2767,3371,3975,1681,2285,2889,2223,2827,3431,2765,3369,3973,3307,3911,4515]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e96:Cached.points 2 96=p96:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v96:p96.all Norm.check=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem c96:CoreScan.checkConeAt 2 Quick.check (96:Fin 128)=true:=by
  rw [← Cached.all_points,e96,← Norm.all_eq]
  exact v96
def p97:List BarData.Vec:=decodeLocal (-32,2,1) 32 16 [60,90,120,150,180,664,694,724,754,784,1268,1298,1328,1358,1388,600,630,660,690,720,1204,1234,1264,1294,1324,1808,1838,1868,1898,1928,1140,1170,1200,1230,1260,1744,1774,1804,1834,1864,2348,2378,2408,2438,2468,1680,1710,1740,1770,1800,2284,2314,2344,2374,2404,2888,2918,2948,2978,3008,59,89,119,149,663,693,723,753,1267,1297,1327,1357,599,629,659,689,1203,1233,1263,1293,1807,1837,1867,1897,1139,1169,1199,1229,1743,1773,1803,1833,2347,2377,2407,2437,28,58,88,118,148,632,662,692,722,752,1236,1266,1296,1326,1356,568,598,628,658,688,1172,1202,1232,1262,1292,1776,1806,1836,1866,1896,1108,1138,1168,1198,1228,1712,1742,1772,1802,1832,2316,2346,2376,2406,2436,27,57,87,117,631,661,691,721,1235,1265,1295,1325,567,597,627,657,1171,1201,1231,1261,1775,1805,1835,1865,1107,1137,1167,1197,1711,1741,1771,1801,2315,2345,2375,2405]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e97:Cached.points 2 97=p97:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v97:p97.all Norm.check=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem c97:CoreScan.checkConeAt 2 Quick.check (97:Fin 128)=true:=by
  rw [← Cached.all_points,e97,← Norm.all_eq]
  exact v97
def p98:List BarData.Vec:=decodeLocal (-25,2,1) 32 8 [19,18,17,16,15,14,49,48,47,46,45,44,79,78,77,76,75,74,109,108,107,106,105,104,303,302,301,300,299,298,333,332,331,330,329,328,363,362,361,360,359,358,393,392,391,390,389,388,587,586,585,584,583,582,617,616,615,614,613,612,647,646,645,644,643,642,677,676,675,674,673,672]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e98:Cached.points 2 98=p98:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v98:p98.all Norm.check=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem c98:CoreScan.checkConeAt 2 Quick.check (98:Fin 128)=true:=by
  rw [← Cached.all_points,e98,← Norm.all_eq]
  exact v98
def p99:List BarData.Vec:=decodeLocal (-32,1,2) 32 8 [284,1080,1876,538,1334,2130,792,1588,2384,1046,1842,2638,1300,2096,2892,568,1364,2160,822,1618,2414,1076,1872,2668,1330,2126,2922,1584,2380,3176,852,1648,2444,1106,1902,2698,1360,2156,2952,1614,2410,3206,1868,2664,3460,1136,1932,2728,1390,2186,2982,1644,2440,3236,1898,2694,3490,2152,2948,3744,283,1079,1875,537,1333,2129,791,1587,2383,1045,1841,2637,567,1363,2159,821,1617,2413,1075,1871,2667,1329,2125,2921,851,1647,2443,1105,1901,2697,1359,2155,2951,1613,2409,3205,28,824,1620,282,1078,1874,536,1332,2128,790,1586,2382,1044,1840,2636,312,1108,1904,566,1362,2158,820,1616,2412,1074,1870,2666,1328,2124,2920,596,1392,2188,850,1646,2442,1104,1900,2696,1358,2154,2950,1612,2408,3204,27,823,1619,281,1077,1873,535,1331,2127,789,1585,2381,311,1107,1903,565,1361,2157,819,1615,2411,1073,1869,2665,595,1391,2187,849,1645,2441,1103,1899,2695,1357,2153,2949]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e99:Cached.points 2 99=p99:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v99:p99.all Norm.check=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem c99:CoreScan.checkConeAt 2 Quick.check (99:Fin 128)=true:=by
  rw [← Cached.all_points,e99,← Norm.all_eq]
  exact v99
def p100:List BarData.Vec:=decodeLocal (-32,1,1) 32 16 [30,572,1114,1656,1594,2136,2678,3220,3158,3700,4242,4784,4722,5264,5806,6348,570,1112,1654,2196,2134,2676,3218,3760,3698,4240,4782,5324,5262,5804,6346,6888,1110,1652,2194,2736,2674,3216,3758,4300,4238,4780,5322,5864,5802,6344,6886,7428,1650,2192,2734,3276,3214,3756,4298,4840,4778,5320,5862,6404,6342,6884,7426,7968,541,1083,1625,2167,2105,2647,3189,3731,3669,4211,4753,5295,1081,1623,2165,2707,2645,3187,3729,4271,4209,4751,5293,5835,1621,2163,2705,3247,3185,3727,4269,4811,4749,5291,5833,6375,2161,2703,3245,3787,3725,4267,4809,5351,5289,5831,6373,6915,29,571,1113,1655,1593,2135,2677,3219,3157,3699,4241,4783,4721,5263,5805,6347,569,1111,1653,2195,2133,2675,3217,3759,3697,4239,4781,5323,5261,5803,6345,6887,1109,1651,2193,2735,2673,3215,3757,4299,4237,4779,5321,5863,5801,6343,6885,7427,1082,1624,2166,2708,2646,3188,3730,4272,4210,4752,5294,5836,1622,2164,2706,3248,3186,3728,4270,4812,4750,5292,5834,6376,2162,2704,3246,3788,3726,4268,4810,5352,5290,5832,6374,6916]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e100:Cached.points 2 100=p100:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v100:p100.all Norm.check=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem c100:CoreScan.checkConeAt 2 Quick.check (100:Fin 128)=true:=by
  rw [← Cached.all_points,e100,← Norm.all_eq]
  exact v100
def p101:List BarData.Vec:=decodeLocal (-25,1,1) 32 4 [21,147,273,399,525,20,146,272,398,524,19,145,271,397,523,18,144,270,396,522,17,143,269,395,521,16,142,268,394,520,177,303,429,555,681,176,302,428,554,680,175,301,427,553,679,174,300,426,552,678,173,299,425,551,677,172,298,424,550,676,333,459,585,711,837,332,458,584,710,836,331,457,583,709,835,330,456,582,708,834,329,455,581,707,833,328,454,580,706,832]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e101:Cached.points 2 101=p101:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v101:p101.all Norm.check=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem c101:CoreScan.checkConeAt 2 Quick.check (101:Fin 128)=true:=by
  rw [← Cached.all_points,e101,← Norm.all_eq]
  exact v101
def p102:List BarData.Vec:=decodeLocal (4,-10,-16) 32 16 [6404,5862,5320,4778,4236,5864,5322,4780,4238,3696,5324,4782,4240,3698,3156,4840,4298,3756,3214,2672,4300,3758,3216,2674,2132,3760,3218,2676,2134,1592,3276,2734,2192,1650,1108,2736,2194,1652,1110,568,2196,1654,1112,570,28,6403,5861,5319,4777,5863,5321,4779,4237,5323,4781,4239,3697,4839,4297,3755,3213,4299,3757,3215,2673,3759,3217,2675,2133,3275,2733,2191,1649,2735,2193,1651,1109,2195,1653,1111,569,6915,6373,5831,5289,6375,5833,5291,4749,5835,5293,4751,4209,5351,4809,4267,3725,4811,4269,3727,3185,4271,3729,3187,2645,3787,3245,2703,2161,3247,2705,2163,1621,2707,2165,1623,1081,7456,6914,6372,5830,5288,6916,6374,5832,5290,4748,6376,5834,5292,4750,4208,5892,5350,4808,4266,3724,5352,4810,4268,3726,3184,4812,4270,3728,3186,2644,4328,3786,3244,2702,2160,3788,3246,2704,2162,1620,3248,2706,2164,1622,1080]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e102:Cached.points 2 102=p102:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v102:p102.all Norm.check=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem c102:CoreScan.checkConeAt 2 Quick.check (102:Fin 128)=true:=by
  rw [← Cached.all_points,e102,← Norm.all_eq]
  exact v102
def p103:List BarData.Vec:=decodeLocal (5,-6,-16) 32 8 [3745,3461,3177,3491,3207,2923,3237,2953,2669,2983,2699,2415,2949,2665,2381,2695,2411,2127,2441,2157,1873,2187,1903,1619,2153,1869,1585,1899,1615,1331,1645,1361,1077,1391,1107,823,1357,1073,789,1103,819,535,849,565,281,595,311,27,3744,3460,3176,3490,3206,2922,3236,2952,2668,2982,2698,2414,2948,2664,2380,2694,2410,2126,2440,2156,1872,2186,1902,1618,2152,1868,1584,1898,1614,1330,1644,1360,1076,1390,1106,822,3489,3205,2921,3235,2951,2667,2981,2697,2413,2727,2443,2159,2693,2409,2125,2439,2155,1871,2185,1901,1617,1931,1647,1363,1897,1613,1329,1643,1359,1075,1389,1105,821,1135,851,567,3488,3204,2920,3234,2950,2666,2980,2696,2412,2726,2442,2158,2692,2408,2124,2438,2154,1870,2184,1900,1616,1930,1646,1362,1896,1612,1328,1642,1358,1074,1388,1104,820,1134,850,566]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e103:Cached.points 2 103=p103:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v103:p103.all Norm.check=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem c103:CoreScan.checkConeAt 2 Quick.check (103:Fin 128)=true:=by
  rw [← Cached.all_points,e103,← Norm.all_eq]
  exact v103
def p104:List BarData.Vec:=decodeLocal (2,-3,-18) 32 4 [2272,2146,2020,1894,2145,2019,1893,1767,2018,1892,1766,1640,1891,1765,1639,1513,1764,1638,1512,1386,1637,1511,1385,1259,1860,1734,1608,1482,1733,1607,1481,1355,1606,1480,1354,1228,1479,1353,1227,1101,1352,1226,1100,974,1225,1099,973,847,1448,1322,1196,1070,1321,1195,1069,943,1194,1068,942,816,1067,941,815,689,940,814,688,562,813,687,561,435,1036,910,784,658,909,783,657,531,782,656,530,404,655,529,403,277,528,402,276,150,401,275,149,23]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e104:Cached.points 2 104=p104:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v104:p104.all Norm.check=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem c104:CoreScan.checkConeAt 2 Quick.check (104:Fin 128)=true:=by
  rw [← Cached.all_points,e104,← Norm.all_eq]
  exact v104
def p105:List BarData.Vec:=decodeLocal (3,-16,-22) 32 16 [9667,8039,6411,4783,9125,7497,5869,4241,8583,6955,5327,3699,8041,6413,4785,3157,8103,6475,4847,3219,7561,5933,4305,2677,7019,5391,3763,2135,6477,4849,3221,1593,6539,4911,3283,1655,5997,4369,2741,1113,5455,3827,2199,571,4913,3285,1657,29,9124,7496,5868,8582,6954,5326,8040,6412,4784,7498,5870,4242,7560,5932,4304,7018,5390,3762,6476,4848,3220,5934,4306,2678,5996,4368,2740,5454,3826,2198,4912,3284,1656,4370,2742,1114,9635,8007,6379,9093,7465,5837,8551,6923,5295,8009,6381,4753,8071,6443,4815,7529,5901,4273,6987,5359,3731,6445,4817,3189,6507,4879,3251,5965,4337,2709,5423,3795,2167,4881,3253,1625,10720,9092,7464,5836,10178,8550,6922,5294,9636,8008,6380,4752,9094,7466,5838,4210,9156,7528,5900,4272,8614,6986,5358,3730,8072,6444,4816,3188,7530,5902,4274,2646,7592,5964,4336,2708,7050,5422,3794,2166,6508,4880,3252,1624,5966,4338,2710,1082]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e105:Cached.points 2 105=p105:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v105:p105.all Norm.check=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem c105:CoreScan.checkConeAt 2 Quick.check (105:Fin 128)=true:=by
  rw [← Cached.all_points,e105,← Norm.all_eq]
  exact v105
def p106:List BarData.Vec:=decodeLocal (4,-16,-26) 32 16 [10628,9574,8520,7466,6412,9000,7946,6892,5838,4784,7372,6318,5264,4210,3156,9064,8010,6956,5902,4848,7436,6382,5328,4274,3220,5808,4754,3700,2646,1592,7500,6446,5392,4338,3284,5872,4818,3764,2710,1656,4244,3190,2136,1082,28,11681,10627,9573,8519,10053,8999,7945,6891,8425,7371,6317,5263,10117,9063,8009,6955,8489,7435,6381,5327,6861,5807,4753,3699,8553,7499,6445,5391,6925,5871,4817,3763,5297,4243,3189,2135,12224,11170,10116,9062,8008,10596,9542,8488,7434,6380,8968,7914,6860,5806,4752,10660,9606,8552,7498,6444,9032,7978,6924,5870,4816,7404,6350,5296,4242,3188,9096,8042,6988,5934,4880,7468,6414,5360,4306,3252,5840,4786,3732,2678,1624,11713,10659,9605,8551,10085,9031,7977,6923,8457,7403,6349,5295,10149,9095,8041,6987,8521,7467,6413,5359,6893,5839,4785,3731,8585,7531,6477,5423,6957,5903,4849,3795,5329,4275,3221,2167]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e106:Cached.points 2 106=p106:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v106:p106.all Norm.check=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem c106:CoreScan.checkConeAt 2 Quick.check (106:Fin 128)=true:=by
  rw [← Cached.all_points,e106,← Norm.all_eq]
  exact v106
def p107:List BarData.Vec:=decodeLocal (4,-7,-22) 32 8 [5056,4801,4546,4291,4036,3781,4514,4259,4004,3749,3494,3239,3972,3717,3462,3207,2952,2697,3430,3175,2920,2665,2410,2155,2888,2633,2378,2123,1868,1613,4260,4005,3750,3495,3240,2985,3718,3463,3208,2953,2698,2443,3176,2921,2666,2411,2156,1901,2634,2379,2124,1869,1614,1359,2092,1837,1582,1327,1072,817,3464,3209,2954,2699,2444,2189,2922,2667,2412,2157,1902,1647,2380,2125,1870,1615,1360,1105,1838,1583,1328,1073,818,563,1296,1041,786,531,276,21]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e107:Cached.points 2 107=p107:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v107:p107.all Norm.check=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem c107:CoreScan.checkConeAt 2 Quick.check (107:Fin 128)=true:=by
  rw [← Cached.all_points,e107,← Norm.all_eq]
  exact v107
def p108:List BarData.Vec:=decodeLocal (-14,-6,3) 16 8 [92,203,314,425,219,330,441,552,346,457,568,679,473,584,695,806,600,711,822,933,727,838,949,1060,458,569,680,791,585,696,807,918,712,823,934,1045,839,950,1061,1172,966,1077,1188,1299,1093,1204,1315,1426,824,935,1046,1157,951,1062,1173,1284,1078,1189,1300,1411,1205,1316,1427,1538,1332,1443,1554,1665,1459,1570,1681,1792]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e108:Cached.points 2 108=p108:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v108:p108.all Norm.check=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem c108:CoreScan.checkConeAt 2 Quick.check (108:Fin 128)=true:=by
  rw [← Cached.all_points,e108,← Norm.all_eq]
  exact v108
def p109:List BarData.Vec:=decodeLocal (-7,1,3) 8 4 [6,38,70,102,134,69,101,133,165,197,132,164,196,228,260,195,227,259,291,323,77,109,141,173,205,140,172,204,236,268,203,235,267,299,331,266,298,330,362,394,148,180,212,244,276,211,243,275,307,339,274,306,338,370,402,337,369,401,433,465,219,251,283,315,347,282,314,346,378,410,345,377,409,441,473,408,440,472,504,536]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e109:Cached.points 2 109=p109:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v109:p109.all Norm.check=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem c109:CoreScan.checkConeAt 2 Quick.check (109:Fin 128)=true:=by
  rw [← Cached.all_points,e109,← Norm.all_eq]
  exact v109
def p110:List BarData.Vec:=decodeLocal (-15,1,2) 16 8 [14,269,524,779,284,539,794,1049,554,809,1064,1319,824,1079,1334,1589,1094,1349,1604,1859,285,540,795,1050,555,810,1065,1320,825,1080,1335,1590,1095,1350,1605,1860,1365,1620,1875,2130,556,811,1066,1321,826,1081,1336,1591,1096,1351,1606,1861,1366,1621,1876,2131,1636,1891,2146,2401,827,1082,1337,1592,1097,1352,1607,1862,1367,1622,1877,2132,1637,1892,2147,2402,1907,2162,2417,2672,141,396,651,411,666,921,681,936,1191,951,1206,1461,412,667,922,682,937,1192,952,1207,1462,1222,1477,1732,683,938,1193,953,1208,1463,1223,1478,1733,1493,1748,2003,954,1209,1464,1224,1479,1734,1494,1749,2004,1764,2019,2274]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e110:Cached.points 2 110=p110:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v110:p110.all Norm.check=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem c110:CoreScan.checkConeAt 2 Quick.check (110:Fin 128)=true:=by
  rw [← Cached.all_points,e110,← Norm.all_eq]
  exact v110
def p111:List BarData.Vec:=decodeLocal (-17,2,3) 16 16 [15,541,1067,1593,2119,286,812,1338,1864,2390,557,1083,1609,2135,2661,828,1354,1880,2406,2932,1099,1625,2151,2677,3203,542,1068,1594,2120,2646,813,1339,1865,2391,2917,1084,1610,2136,2662,3188,1355,1881,2407,2933,3459,1626,2152,2678,3204,3730,1069,1595,2121,2647,3173,1340,1866,2392,2918,3444,1611,2137,2663,3189,3715,1882,2408,2934,3460,3986,2153,2679,3205,3731,4257,1596,2122,2648,3174,3700,1867,2393,2919,3445,3971,2138,2664,3190,3716,4242,2409,2935,3461,3987,4513,2680,3206,3732,4258,4784]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e111:Cached.points 2 111=p111:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v111:p111.all Norm.check=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem c111:CoreScan.checkConeAt 2 Quick.check (111:Fin 128)=true:=by
  rw [← Cached.all_points,e111,← Norm.all_eq]
  exact v111
def p112:List BarData.Vec:=decodeLocal (1,-16,1) 16 16 [240,481,722,450,691,932,660,901,1142,870,1111,1352,480,721,962,690,931,1172,900,1141,1382,1110,1351,1592,720,961,1202,930,1171,1412,1140,1381,1622,1350,1591,1832,960,1201,1442,1170,1411,1652,1380,1621,1862,1590,1831,2072,1200,1441,1682,1410,1651,1892,1620,1861,2102,1830,2071,2312,465,706,947,675,916,1157,885,1126,1367,705,946,1187,915,1156,1397,1125,1366,1607,945,1186,1427,1155,1396,1637,1365,1606,1847,1185,1426,1667,1395,1636,1877,1605,1846,2087]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e112:Cached.points 2 112=p112:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v112:p112.all Norm.check=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem c112:CoreScan.checkConeAt 2 Quick.check (112:Fin 128)=true:=by
  rw [← Cached.all_points,e112,← Norm.all_eq]
  exact v112
def p113:List BarData.Vec:=decodeLocal (1,-10,3) 4 16 [96,284,472,157,345,533,218,406,594,156,344,532,217,405,593,278,466,654,216,404,592,277,465,653,338,526,714,276,464,652,337,525,713,398,586,774,336,524,712,397,585,773,458,646,834,32,220,408,93,281,469,154,342,530,92,280,468,153,341,529,214,402,590,152,340,528,213,401,589,274,462,650,212,400,588,273,461,649,334,522,710]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e113:Cached.points 2 113=p113:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v113:p113.all Norm.check=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem c113:CoreScan.checkConeAt 2 Quick.check (113:Fin 128)=true:=by
  rw [← Cached.all_points,e113,← Norm.all_eq]
  exact v113
def p114:List BarData.Vec:=decodeLocal (-3,-7,2) 4 8 [59,122,185,248,151,214,277,340,243,306,369,432,87,150,213,276,179,242,305,368,271,334,397,460,115,178,241,304,207,270,333,396,299,362,425,488,143,206,269,332,235,298,361,424,327,390,453,516,171,234,297,360,263,326,389,452,355,418,481,544,27,90,153,216,119,182,245,308,211,274,337,400,55,118,181,244,147,210,273,336,239,302,365,428,83,146,209,272,175,238,301,364,267,330,393,456,111,174,237,300,203,266,329,392,295,358,421,484]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e114:Cached.points 2 114=p114:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v114:p114.all Norm.check=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem c114:CoreScan.checkConeAt 2 Quick.check (114:Fin 128)=true:=by
  rw [← Cached.all_points,e114,← Norm.all_eq]
  exact v114
def p115:List BarData.Vec:=decodeLocal (-9,-7,3) 16 8 [104,470,836,1202,359,725,1091,1457,614,980,1346,1712,216,582,948,1314,471,837,1203,1569,726,1092,1458,1824,328,694,1060,1426,583,949,1315,1681,838,1204,1570,1936,440,806,1172,1538,695,1061,1427,1793,950,1316,1682,2048,231,597,963,486,852,1218,741,1107,1473,343,709,1075,598,964,1330,853,1219,1585,455,821,1187,710,1076,1442,965,1331,1697,567,933,1299,822,1188,1554,1077,1443,1809]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e115:Cached.points 2 115=p115:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v115:p115.all Norm.check=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem c115:CoreScan.checkConeAt 2 Quick.check (115:Fin 128)=true:=by
  rw [← Cached.all_points,e115,← Norm.all_eq]
  exact v115
def p116:List BarData.Vec:=decodeLocal (1,-19,1) 4 32 [64,57,50,180,173,166,296,289,282,412,405,398,188,181,174,304,297,290,420,413,406,536,529,522,312,305,298,428,421,414,544,537,530,660,653,646,436,429,422,552,545,538,668,661,654,784,777,770,60,53,46,176,169,162,292,285,278,184,177,170,300,293,286,416,409,402,308,301,294,424,417,410,540,533,526,432,425,418,548,541,534,664,657,650]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e116:Cached.points 2 116=p116:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v116:p116.all Norm.check=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem c116:CoreScan.checkConeAt 2 Quick.check (116:Fin 128)=true:=by
  rw [← Cached.all_points,e116,← Norm.all_eq]
  exact v116
def p117:List BarData.Vec:=decodeLocal (1,-19,1) 16 32 [257,723,1189,226,692,1158,195,661,1127,164,630,1096,753,1219,1685,722,1188,1654,691,1157,1623,660,1126,1592,1249,1715,2181,1218,1684,2150,1187,1653,2119,1156,1622,2088,1745,2211,2677,1714,2180,2646,1683,2149,2615,1652,2118,2584,2241,2707,3173,2210,2676,3142,2179,2645,3111,2148,2614,3080,272,738,1204,241,707,1173,210,676,1142,179,645,1111,768,1234,1700,737,1203,1669,706,1172,1638,675,1141,1607,1264,1730,2196,1233,1699,2165,1202,1668,2134,1171,1637,2103,1760,2226,2692,1729,2195,2661,1698,2164,2630,1667,2133,2599]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e117:Cached.points 2 117=p117:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v117:p117.all Norm.check=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem c117:CoreScan.checkConeAt 2 Quick.check (117:Fin 128)=true:=by
  rw [← Cached.all_points,e117,← Norm.all_eq]
  exact v117
def p118:List BarData.Vec:=decodeLocal (-9,-10,2) 16 16 [647,886,1125,1364,1397,1636,1875,2114,2147,2386,2625,2864,887,1126,1365,1604,1637,1876,2115,2354,2387,2626,2865,3104,1127,1366,1605,1844,1877,2116,2355,2594,2627,2866,3105,3344,1367,1606,1845,2084,2117,2356,2595,2834,2867,3106,3345,3584,152,391,630,869,902,1141,1380,1619,1652,1891,2130,2369,392,631,870,1109,1142,1381,1620,1859,1892,2131,2370,2609,632,871,1110,1349,1382,1621,1860,2099,2132,2371,2610,2849,872,1111,1350,1589,1622,1861,2100,2339,2372,2611,2850,3089]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e118:Cached.points 2 118=p118:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v118:p118.all Norm.check=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem c118:CoreScan.checkConeAt 2 Quick.check (118:Fin 128)=true:=by
  rw [← Cached.all_points,e118,← Norm.all_eq]
  exact v118
def p119:List BarData.Vec:=decodeLocal (-3,-16,1) 4 16 [63,115,167,219,122,174,226,278,181,233,285,337,240,292,344,396,123,175,227,279,182,234,286,338,241,293,345,397,300,352,404,456,183,235,287,339,242,294,346,398,301,353,405,457,360,412,464,516,243,295,347,399,302,354,406,458,361,413,465,517,420,472,524,576,59,111,163,118,170,222,177,229,281,236,288,340,119,171,223,178,230,282,237,289,341,296,348,400,179,231,283,238,290,342,297,349,401,356,408,460,239,291,343,298,350,402,357,409,461,416,468,520]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e119:Cached.points 2 119=p119:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v119:p119.all Norm.check=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem c119:CoreScan.checkConeAt 2 Quick.check (119:Fin 128)=true:=by
  rw [← Cached.all_points,e119,← Norm.all_eq]
  exact v119
def p120:List BarData.Vec:=decodeLocal (-15,3,3) 16 16 [13,540,1067,1594,2121,284,811,1338,1865,2392,555,1082,1609,2136,2663,826,1353,1880,2407,2934,1097,1624,2151,2678,3205,1368,1895,2422,2949,3476,827,1354,1881,2408,2935,1098,1625,2152,2679,3206,1369,1896,2423,2950,3477,1640,2167,2694,3221,3748,1911,2438,2965,3492,4019,2182,2709,3236,3763,4290,1641,2168,2695,3222,3749,1912,2439,2966,3493,4020,2183,2710,3237,3764,4291,2454,2981,3508,4035,4562,2725,3252,3779,4306,4833,2996,3523,4050,4577,5104]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e120:Cached.points 2 120=p120:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v120:p120.all Norm.check=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem c120:CoreScan.checkConeAt 2 Quick.check (120:Fin 128)=true:=by
  rw [← Cached.all_points,e120,← Norm.all_eq]
  exact v120
def p121:List BarData.Vec:=decodeLocal (-6,2,1) 8 32 [278,558,838,542,822,1102,806,1086,1366,1070,1350,1630,1068,1348,1628,1332,1612,1892,1596,1876,2156,1860,2140,2420,1858,2138,2418,2122,2402,2682,2386,2666,2946,2650,2930,3210,2648,2928,3208,2912,3192,3472,3176,3456,3736,3440,3720,4000,6,286,566,270,550,830,534,814,1094,798,1078,1358,796,1076,1356,1060,1340,1620,1324,1604,1884,1588,1868,2148,1586,1866,2146,1850,2130,2410,2114,2394,2674,2378,2658,2938,2376,2656,2936,2640,2920,3200,2904,3184,3464,3168,3448,3728,533,813,1093,797,1077,1357,1061,1341,1621,1325,1605,1885,1323,1603,1883,1587,1867,2147,1851,2131,2411,2115,2395,2675,2113,2393,2673,2377,2657,2937,2641,2921,3201,2905,3185,3465,541,821,1101,805,1085,1365,1069,1349,1629,1333,1613,1893,1331,1611,1891,1595,1875,2155,1859,2139,2419,2123,2403,2683,2121,2401,2681,2385,2665,2945,2649,2929,3209,2913,3193,3473]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e121:Cached.points 2 121=p121:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v121:p121.all Norm.check=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem c121:CoreScan.checkConeAt 2 Quick.check (121:Fin 128)=true:=by
  rw [← Cached.all_points,e121,← Norm.all_eq]
  exact v121
def p122:List BarData.Vec:=decodeLocal (-10,3,2) 16 32 [1080,1623,2166,2709,3252,1640,2183,2726,3269,3812,2200,2743,3286,3829,4372,2662,3205,3748,4291,4834,3222,3765,4308,4851,5394,3782,4325,4868,5411,5954,4244,4787,5330,5873,6416,4804,5347,5890,6433,6976,5364,5907,6450,6993,7536,25,568,1111,1654,585,1128,1671,2214,1145,1688,2231,2774,1607,2150,2693,3236,2167,2710,3253,3796,2727,3270,3813,4356,3189,3732,4275,4818,3749,4292,4835,5378,4309,4852,5395,5938,9,552,1095,1638,2181,569,1112,1655,2198,2741,1129,1672,2215,2758,3301,1591,2134,2677,3220,3763,2151,2694,3237,3780,4323,2711,3254,3797,4340,4883,3173,3716,4259,4802,5345,3733,4276,4819,5362,5905,4293,4836,5379,5922,6465,536,1079,1622,2165,1096,1639,2182,2725,1656,2199,2742,3285,2118,2661,3204,3747,2678,3221,3764,4307,3238,3781,4324,4867,3700,4243,4786,5329,4260,4803,5346,5889,4820,5363,5906,6449]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e122:Cached.points 2 122=p122:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v122:p122.all Norm.check=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem c122:CoreScan.checkConeAt 2 Quick.check (122:Fin 128)=true:=by
  rw [← Cached.all_points,e122,← Norm.all_eq]
  exact v122
def p123:List BarData.Vec:=decodeLocal (-15,5,4) 16 32 [12,539,1066,1593,2120,2647,555,1082,1609,2136,2663,3190,1098,1625,2152,2679,3206,3733,1641,2168,2695,3222,3749,4276,1594,2121,2648,3175,3702,4229,2137,2664,3191,3718,4245,4772,2680,3207,3734,4261,4788,5315,3223,3750,4277,4804,5331,5858,3176,3703,4230,4757,5284,5811,3719,4246,4773,5300,5827,6354,4262,4789,5316,5843,6370,6897,4805,5332,5859,6386,6913,7440]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e123:Cached.points 2 123=p123:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v123:p123.all Norm.check=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem c123:CoreScan.checkConeAt 2 Quick.check (123:Fin 128)=true:=by
  rw [← Cached.all_points,e123,← Norm.all_eq]
  exact v123
def p124:List BarData.Vec:=decodeLocal (-10,2,3) 16 16 [808,1335,1862,2389,2916,1622,2149,2676,3203,3730,2436,2963,3490,4017,4544,1592,2119,2646,3173,3700,2406,2933,3460,3987,4514,3220,3747,4274,4801,5328,2376,2903,3430,3957,4484,3190,3717,4244,4771,5298,4004,4531,5058,5585,6112,280,807,1334,1861,1094,1621,2148,2675,1908,2435,2962,3489,1064,1591,2118,2645,1878,2405,2932,3459,2692,3219,3746,4273,1848,2375,2902,3429,2662,3189,3716,4243,3476,4003,4530,5057,9,536,1063,1590,2117,823,1350,1877,2404,2931,1637,2164,2691,3218,3745,793,1320,1847,2374,2901,1607,2134,2661,3188,3715,2421,2948,3475,4002,4529,1577,2104,2631,3158,3685,2391,2918,3445,3972,4499,3205,3732,4259,4786,5313,265,792,1319,1846,1079,1606,2133,2660,1893,2420,2947,3474,1049,1576,2103,2630,1863,2390,2917,3444,2677,3204,3731,4258,1833,2360,2887,3414,2647,3174,3701,4228,3461,3988,4515,5042]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e124:Cached.points 2 124=p124:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v124:p124.all Norm.check=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem c124:CoreScan.checkConeAt 2 Quick.check (124:Fin 128)=true:=by
  rw [← Cached.all_points,e124,← Norm.all_eq]
  exact v124
def p125:List BarData.Vec:=decodeLocal (-6,1,1) 8 16 [6,412,818,1224,142,548,954,1360,278,684,1090,1496,414,820,1226,1632,398,804,1210,1616,534,940,1346,1752,670,1076,1482,1888,806,1212,1618,2024,790,1196,1602,2008,926,1332,1738,2144,1062,1468,1874,2280,1198,1604,2010,2416,1182,1588,1994,2400,1318,1724,2130,2536,1454,1860,2266,2672,1590,1996,2402,2808,141,547,953,277,683,1089,413,819,1225,549,955,1361,533,939,1345,669,1075,1481,805,1211,1617,941,1347,1753,925,1331,1737,1061,1467,1873,1197,1603,2009,1333,1739,2145,1317,1723,2129,1453,1859,2265,1589,1995,2401,1725,2131,2537,405,811,1217,541,947,1353,677,1083,1489,813,1219,1625,797,1203,1609,933,1339,1745,1069,1475,1881,1205,1611,2017,1189,1595,2001,1325,1731,2137,1461,1867,2273,1597,2003,2409,134,540,946,1352,270,676,1082,1488,406,812,1218,1624,542,948,1354,1760,526,932,1338,1744,662,1068,1474,1880,798,1204,1610,2016,934,1340,1746,2152,918,1324,1730,2136,1054,1460,1866,2272,1190,1596,2002,2408,1326,1732,2138,2544]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e125:Cached.points 2 125=p125:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v125:p125.all Norm.check=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem c125:CoreScan.checkConeAt 2 Quick.check (125:Fin 128)=true:=by
  rw [← Cached.all_points,e125,← Norm.all_eq]
  exact v125
def p126:List BarData.Vec:=decodeLocal (1,1,2) 16 8 [2,148,294,131,277,423,260,406,552,389,535,681,402,548,694,531,677,823,660,806,952,789,935,1081,802,948,1094,931,1077,1223,1060,1206,1352,1189,1335,1481,1202,1348,1494,1331,1477,1623,1460,1606,1752,1589,1735,1881,1,147,293,130,276,422,259,405,551,388,534,680,401,547,693,530,676,822,659,805,951,788,934,1080,801,947,1093,930,1076,1222,1059,1205,1351,1188,1334,1480,129,275,421,258,404,550,387,533,679,516,662,808,529,675,821,658,804,950,787,933,1079,916,1062,1208,929,1075,1221,1058,1204,1350,1187,1333,1479,1316,1462,1608,128,274,420,257,403,549,386,532,678,515,661,807,528,674,820,657,803,949,786,932,1078,915,1061,1207,928,1074,1220,1057,1203,1349,1186,1332,1478,1315,1461,1607]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e126:Cached.points 2 126=p126:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v126:p126.all Norm.check=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem c126:CoreScan.checkConeAt 2 Quick.check (126:Fin 128)=true:=by
  rw [← Cached.all_points,e126,← Norm.all_eq]
  exact v126
def p127:List BarData.Vec:=decodeLocal (1,1,1) 8 16 [1,137,273,409,545,139,275,411,547,683,277,413,549,685,821,393,529,665,801,937,531,667,803,939,1075,669,805,941,1077,1213,785,921,1057,1193,1329,923,1059,1195,1331,1467,1061,1197,1333,1469,1605,1177,1313,1449,1585,1721,1315,1451,1587,1723,1859,1453,1589,1725,1861,1997,0,136,272,408,138,274,410,546,276,412,548,684,392,528,664,800,530,666,802,938,668,804,940,1076,784,920,1056,1192,922,1058,1194,1330,1060,1196,1332,1468,1176,1312,1448,1584,1314,1450,1586,1722,1452,1588,1724,1860,265,401,537,673,403,539,675,811,541,677,813,949,657,793,929,1065,795,931,1067,1203,933,1069,1205,1341,1049,1185,1321,1457,1187,1323,1459,1595,1325,1461,1597,1733,128,264,400,536,672,266,402,538,674,810,404,540,676,812,948,520,656,792,928,1064,658,794,930,1066,1202,796,932,1068,1204,1340,912,1048,1184,1320,1456,1050,1186,1322,1458,1594,1188,1324,1460,1596,1732]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e127:Cached.points 2 127=p127:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v127:p127.all Norm.check=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem c127:CoreScan.checkConeAt 2 Quick.check (127:Fin 128)=true:=by
  rw [← Cached.all_points,e127,← Norm.all_eq]
  exact v127
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tight_scan (c:Fin 128):CoreScan.checkConeAt 2 Quick.check c=true:=by
  fin_cases c
  · exact c0
  · exact c1
  · exact c2
  · exact c3
  · exact c4
  · exact c5
  · exact c6
  · exact c7
  · exact c8
  · exact c9
  · exact c10
  · exact c11
  · exact c12
  · exact c13
  · exact c14
  · exact c15
  · exact c16
  · exact c17
  · exact c18
  · exact c19
  · exact c20
  · exact c21
  · exact c22
  · exact c23
  · exact c24
  · exact c25
  · exact c26
  · exact c27
  · exact c28
  · exact c29
  · exact c30
  · exact c31
  · exact c32
  · exact c33
  · exact c34
  · exact c35
  · exact c36
  · exact c37
  · exact c38
  · exact c39
  · exact c40
  · exact c41
  · exact c42
  · exact c43
  · exact c44
  · exact c45
  · exact c46
  · exact c47
  · exact c48
  · exact c49
  · exact c50
  · exact c51
  · exact c52
  · exact c53
  · exact c54
  · exact c55
  · exact c56
  · exact c57
  · exact c58
  · exact c59
  · exact c60
  · exact c61
  · exact c62
  · exact c63
  · exact c64
  · exact c65
  · exact c66
  · exact c67
  · exact c68
  · exact c69
  · exact c70
  · exact c71
  · exact c72
  · exact c73
  · exact c74
  · exact c75
  · exact c76
  · exact c77
  · exact c78
  · exact c79
  · exact c80
  · exact c81
  · exact c82
  · exact c83
  · exact c84
  · exact c85
  · exact c86
  · exact c87
  · exact c88
  · exact c89
  · exact c90
  · exact c91
  · exact c92
  · exact c93
  · exact c94
  · exact c95
  · exact c96
  · exact c97
  · exact c98
  · exact c99
  · exact c100
  · exact c101
  · exact c102
  · exact c103
  · exact c104
  · exact c105
  · exact c106
  · exact c107
  · exact c108
  · exact c109
  · exact c110
  · exact c111
  · exact c112
  · exact c113
  · exact c114
  · exact c115
  · exact c116
  · exact c117
  · exact c118
  · exact c119
  · exact c120
  · exact c121
  · exact c122
  · exact c123
  · exact c124
  · exact c125
  · exact c126
  · exact c127
end OpenMath.A299896.CoreCertificate
theorem OMA.solution:type_of% @OMA.S_oeis_a299896.main:=
  OpenMath.A299896.BarHistogram.root_of_ledger OpenMath.A299896.BarData.model OpenMath.A299896.BarHistogram.ledger_checked (OpenMath.A299896.metric_of_tight_scan OpenMath.A299896.CoreCertificate.tight_scan)
