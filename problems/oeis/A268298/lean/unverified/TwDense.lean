import TwBand
open Finset OMA.S_oeis_a268298
namespace A268298

open Filter MeasureTheory Topology Set ArithmeticFunction

lemma tw_bound {d : ℕ} (hd : 1<d) (m : ℕ) :
    ∀ᶠ c : ℕ in atTop, ∀ w : TwRow d m, w.c=c → w.r.Q≤c := by
  by_contra hf
  rw [not_eventually,frequently_atTop] at hf
  push Not at hf
  choose c h w hw hq using hf
  exact tw_no_seq w hd (tendsto_atTop_mono (fun i => (h i).trans (hw i).symm.le) tendsto_id)
    (tendsto_atTop_mono (fun i => (h i).trans (hq i).le) tendsto_id)

lemma tw_make {k n d c : ℕ} (r : TmRow k n) (hc : 3≤c)
    (hd : 3^(k+1)=d ∨ d.Prime ∧ d∣r.M) (hq : c*d<r.Q) :
    ∃ w : TwRow d (twSpan r c).card, w.c=c ∧ w.r.Q=r.Q := by
  let S := twSpan r c
  let e : Fin S.card ↪ Fin n := (equivFin S).symm.toEmbedding.trans (Function.Embedding.subtype _)
  have he : Finset.univ.image e=S := by
    ext j
    constructor
    · intro hj
      obtain ⟨l,_,rfl⟩ := mem_image.mp hj
      exact ((equivFin S).symm l).property
    intro hj
    obtain ⟨l,hl⟩ := (equivFin S).symm.surjective ⟨j,hj⟩
    exact mem_image.mpr ⟨l,mem_univ _,congrArg Subtype.val hl⟩
  refine ⟨⟨k,n,r,c,hc,hd,e,?_,?_⟩,rfl,rfl⟩
  · obtain ⟨j,hj⟩ := tw_low r hd
    rw [he]
    exact ⟨j,mem_sdiff.mpr ⟨mem_univ _,fun hh =>
      (not_le_of_gt hq) (((mem_filter.mp hh).2).trans (Nat.mul_le_mul_left c hj))⟩⟩
  rw [he]
  intro j hj
  exact lt_of_not_ge fun h => hj (mem_filter.mpr ⟨mem_univ _,h⟩)

theorem central_divisors {d : ℕ} (hd : 1<d) (B : ℕ) :
    ∀ᶠ c : ℕ in atTop, ∀ k M : ℕ, 1<M → ¬3∣M → (3^(k+1)=d ∨ d.Prime ∧ d∣M) →
      c*d<Nat.sqrt (3^(k+1)*M) → a (3^k*M)=1 →
      B < (twBand (Nat.sqrt (3^(k+1)*M)) c M).card := by
  have hh : ∀ᶠ c : ℕ in atTop, ∀ m ∈ Finset.range (B+1), ∀ w : TwRow d m, w.c=c → w.r.Q≤c :=
    (eventually_all_finset _).mpr fun m _ => tw_bound hd m
  filter_upwards [hh,eventually_ge_atTop (3:ℕ)] with c h hc k M hM h3 hm hq he
  let r : TmRow k (tmTerms M).card := ⟨M,hM,h3,he,(equivFin _).symm⟩
  by_contra! hf
  have h1 : (twSpan r c).card ≤ B := (tw_span_card r c).trans hf
  obtain ⟨w,hw,hw'⟩ := tw_make (d:=d) r hc hm hq
  have h2 := h _ (mem_range.mpr (Nat.lt_succ_of_le h1)) w hw
  rw [hw'] at h2
  exact (not_le_of_gt hq) (h2.trans (Nat.le_mul_of_pos_right _ (by omega)))
