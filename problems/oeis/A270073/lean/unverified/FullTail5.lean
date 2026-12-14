import FullR5

namespace FourSquareRefinement.PivotMin
open River Spin Sector

lemma change_step (s : State) (f : Spin) (i : Bool) :
    change s (shear f i)=step (change s f) i := by
  cases i <;> simp [step,shear,change,nextVal] <;> and_intros <;> ring

lemma build_action (s : State) (a b c d : ℤ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hd : 0≤d)
    (he : a*b-c*d=1) : ∃ l, run s l=change s ⟨a,b,c,d⟩ := by
  rcases dominates ha hb hc hd he with ⟨h₁,h₂,h₃⟩|⟨h₁,h₂,h₃⟩|⟨rfl,rfl,rfl,rfl⟩
  · obtain ⟨l,hl⟩ := build_action s (a-d) b (c-b) d (by omega) hb (by omega) hd
      (by linear_combination he)
    exact ⟨l++[true],by rw [append,hl,← change_step];simp [shear]⟩
  · obtain ⟨l,hl⟩ := build_action s a (b-c) c (d-a) ha (by omega) hc (by omega)
      (by linear_combination he)
    exact ⟨l++[false],by rw [append,hl,← change_step];simp [shear]⟩
  exact ⟨[],by cases s;simp [run,change]⟩
termination_by (a+b+c+d).toNat
decreasing_by all_goals omega

end FourSquareRefinement.PivotMin

namespace FourSquareRefinement.PivotMin
open Sector Spin
variable {f g : Spin} {v : Point} {a b c d D : ℤ}

open River
lemma agree (h : a*b-c*d=1) :
    0≤a*c ∧ 0≤d*b ∨ a*c≤0 ∧ d*b≤0 := by
  have hh : 0≤(a*c)*(d*b) := by
    rw [show (a*c)*(d*b)=(c*d+1)*(c*d) by linear_combination c*d*h]
    rcases le_or_gt 0 (c*d) with ht|ht
    · exact mul_nonneg (by omega) ht
    exact mul_nonneg_of_nonpos_of_nonpos (by omega) ht.le
  exact mul_nonneg_iff.mp hh

lemma abs_action (s : State) (h : a*b-c*d=1) :
    ∃ t : State, (t=s ∨ t=⟨s.A,-s.B,s.C⟩) ∧
      (change s ⟨a,b,c,d⟩).A=(change t ⟨|a|,|b|,|c|,|d|⟩).A ∧
      (change s ⟨a,b,c,d⟩).C=(change t ⟨|a|,|b|,|c|,|d|⟩).C := by
  rcases agree h with ⟨ha,hb⟩|⟨ha,hb⟩
  · refine ⟨s,.inl rfl,?_⟩
    simp only [change,sq_abs]
    rw [mul_assoc (2*s.B) |a|,mul_assoc (2*s.B) |d|,← abs_mul,← abs_mul,
      abs_of_nonneg ha,abs_of_nonneg hb]
    constructor <;> ring
  refine ⟨_,.inr rfl,?_⟩
  simp only [change,sq_abs]
  rw [mul_assoc (2* -s.B) |a|,mul_assoc (2* -s.B) |d|,← abs_mul,← abs_mul,
    abs_of_nonpos ha,abs_of_nonpos hb]
  constructor <;> ring

end FourSquareRefinement.PivotMin

namespace FourSquareRefinement.PivotMin
open Sector Spin
variable {f g : Spin} {v : Point} {a b c D : ℤ}

open River
theorem reach {s : State} {n : ℕ} {x y : ℤ} (hg : pivot g=1)
    (he : score n x y (change s g)) :
    ∃ t : State, (t=s ∨ t=⟨s.A,-s.B,s.C⟩) ∧ success n x y t := by
  obtain ⟨a,b,c,d⟩ := g
  change a*b-c*d=1 at hg
  obtain ⟨t,ht,h₁,h₂⟩ := abs_action s hg
  unfold score at he
  rw [h₁,h₂] at he
  refine ⟨t,ht,?_⟩
  rcases unit_abs (.inl hg) with h|h
  · obtain ⟨l,hl⟩ := build_action t |a| |b| |c| |d| (abs_nonneg _) (abs_nonneg _)
      (abs_nonneg _) (abs_nonneg _) h
    exact ⟨l,by rw [hl];exact he⟩
  obtain ⟨l,hl⟩ := build_action t |d| |c| |b| |a| (abs_nonneg _) (abs_nonneg _)
    (abs_nonneg _) (abs_nonneg _) (by linarith only [h])
  exact ⟨l,by rw [hl];exact Or.symm he⟩

def search (n : ℕ) :=
  ∃ (x y e k h : ℤ) (s : State), 0<x*y ∧ e*k≠0 ∧ 2*|h|≤|e| ∧
    5*(e*k)^2≤4*(x*y) ∧ River.disc s=x*y ∧
    base x y ⟨e,k,0,h⟩=scaled (e*k) s ∧ success n x y s

theorem search_iff {n : ℕ} (hn : n%8=7) : Good n ↔ search n := by
  constructor
  · intro h
    obtain ⟨x,y,e,k,h,s,g,hp,hm,hh,hw,hg,hd,he,hs⟩ := (triangular_iff hn).mp h
    obtain ⟨t,ht,hwit⟩ := reach hg hs
    rcases ht with rfl|rfl
    · exact ⟨x,y,e,k,h,t,hp,hm,hh,hw,hd,he,hwit⟩
    refine ⟨x,y,e,k,-h,_,hp,hm,by rwa [abs_neg],hw,?_,?_,hwit⟩
    · simpa [River.disc] using hd
    simp only [base,scaled,Sector.left,Sector.right,Sector.cross,State.mk.injEq] at he ⊢
    obtain ⟨h₁,h₂,h₃⟩ := he
    exact ⟨h₁,by linarith,by rw [neg_sq];exact h₃⟩
  rintro ⟨x,y,e,k,h,s,hp,_,_,_,hd,_,l,hs⟩
  exact hs.good hp.le ((invariant_run s l).trans hd)

end FourSquareRefinement.PivotMin
#print axioms FourSquareRefinement.SplitConic.product
#print axioms FourSquareRefinement.SplitConic.factored
#print axioms FourSquareRefinement.SplitConic.linear
#print axioms FourSquareRefinement.SplitConic.param
#print axioms FourSquareRefinement.SplitConic.tangent
#print axioms FourSquareRefinement.SplitConic.tangent_param
#print axioms FourSquareRefinement.SplitConic.swap_data
#print axioms FourSquareRefinement.SplitConic.no_minus
#print axioms FourSquareRefinement.SplitConic.rotate_choice
#print axioms FourSquareRefinement.SplitConic.nonzero
#print axioms FourSquareRefinement.SplitConic.root_iff
#print axioms FourSquareRefinement.SplitConic.oriented_iff
#print axioms FourSquareRefinement.SplitConic.small_center
#print axioms FourSquareRefinement.SplitConic.square_center
#print axioms FourSquareRefinement.SplitConic.center_nonzero
#print axioms FourSquareRefinement.SplitConic.Ray.root
#print axioms FourSquareRefinement.SplitConic.Ray.witness
#print axioms FourSquareRefinement.SplitConic.ray_iff
#print axioms FourSquareRefinement.Collision.norm_nonneg
#print axioms FourSquareRefinement.Collision.dot_square
#print axioms FourSquareRefinement.Collision.cone_expand
#print axioms FourSquareRefinement.Collision.square_le
#print axioms FourSquareRefinement.Collision.polar_square
#print axioms FourSquareRefinement.Collision.error_square
#print axioms FourSquareRefinement.Collision.vanishing
#print axioms FourSquareRefinement.Collision.Link.dot_eq
#print axioms FourSquareRefinement.Collision.Link.q_eq
#print axioms FourSquareRefinement.Collision.Link.b_eq
#print axioms FourSquareRefinement.Collision.Link.reduced
#print axioms FourSquareRefinement.Collision.Link.disc
#print axioms FourSquareRefinement.Collision.Link.dot_le
#print axioms FourSquareRefinement.Collision.Link.refl_cone
#print axioms FourSquareRefinement.Collision.Link.refl_eq
#print axioms FourSquareRefinement.Collision.Link.refl_norm
#print axioms FourSquareRefinement.Collision.Link.b_bound
#print axioms FourSquareRefinement.Collision.Link.j_bound
#print axioms FourSquareRefinement.Collision.Link.m_nonneg
#print axioms FourSquareRefinement.Collision.Link.k_nonneg
#print axioms FourSquareRefinement.Collision.Link.cross_bound
#print axioms FourSquareRefinement.Collision.Link.refl_bound
#print axioms FourSquareRefinement.Collision.Link.refl_zero
#print axioms FourSquareRefinement.Collision.Link.same_multiple
#print axioms FourSquareRefinement.Collision.Link.force
#print axioms FourSquareRefinement.Collision.disc_square
#print axioms FourSquareRefinement.Collision.no_double
#print axioms FourSquareRefinement.Collision.smaller
#print axioms FourSquareRefinement.Clifford.square
#print axioms FourSquareRefinement.Clifford.anti
#print axioms FourSquareRefinement.Clifford.j_zero
#print axioms FourSquareRefinement.Clifford.j_square
#print axioms FourSquareRefinement.Clifford.image
#print axioms FourSquareRefinement.Clifford.lagrange
#print axioms FourSquareRefinement.Clifford.nontrivial
#print axioms FourSquareRefinement.Clifford.primitive
#print axioms FourSquareRefinement.Clifford.unscale
#print axioms FourSquareRefinement.Clifford.kernel
#print axioms FourSquareRefinement.Clifford.produce
#print axioms FourSquareRefinement.Clifford.common
#print axioms FourSquareRefinement.Clifford.k_not_three
#print axioms FourSquareRefinement.Clifford.unpaired
#print axioms FourSquareRefinement.Clifford.exchange
#print axioms FourSquareRefinement.Clifford.normalize
#print axioms FourSquareRefinement.Clifford.extract
#print axioms FourSquareRefinement.Clifford.exchange_det
#print axioms FourSquareRefinement.Clifford.plane
#print axioms FourSquareRefinement.Clifford.possible
#print axioms FourSquareRefinement.Clifford.NormPlane.no_three
#print axioms FourSquareRefinement.Clifford.NormPlane.even_three
#print axioms FourSquareRefinement.Clifford.NormPlane.nine
#print axioms FourSquareRefinement.Clifford.NormPlane.residues
#print axioms FourSquareRefinement.Collision.Link.shared
#print axioms FourSquareRefinement.Collision.Link.det
#print axioms FourSquareRefinement.Collision.Link.plane
#print axioms FourSquareRefinement.Clifford.fourth_small
#print axioms FourSquareRefinement.Clifford.low_table
#print axioms FourSquareRefinement.Clifford.five
#print axioms FourSquareRefinement.Clifford.low_square
#print axioms FourSquareRefinement.Collision.Link.square_neg_delta
#print axioms FourSquareRefinement.Collision.Link.delta_nonsquare
#print axioms FourSquareRefinement.Collision.Link.rigid
#print axioms FourSquareRefinement.Collision.Link.direction
#print axioms FourSquareRefinement.Collision.Link.same
#print axioms FourSquareRefinement.Sector.select_sign
#print axioms FourSquareRefinement.Sector.five
#print axioms FourSquareRefinement.Sector.pair_eight
#print axioms FourSquareRefinement.Sector.classify
#print axioms FourSquareRefinement.Sector.not_square
#print axioms FourSquareRefinement.Sector.identity
#print axioms FourSquareRefinement.Sector.kernel
#print axioms FourSquareRefinement.Sector.coords
#print axioms FourSquareRefinement.Sector.relation
#print axioms FourSquareRefinement.Sector.pivot_ne
#print axioms FourSquareRefinement.Sector.no_aligned
#print axioms FourSquareRefinement.Sector.pivot_bound
#print axioms FourSquareRefinement.Sector.det
#print axioms FourSquareRefinement.Sector.form
#print axioms FourSquareRefinement.Sector.complete
#print axioms FourSquareRefinement.Sector.Fits.good
#print axioms FourSquareRefinement.Sector.fits_of
#print axioms FourSquareRefinement.Sector.fits_iff
#print axioms FourSquareRefinement.Sector.fits_left
#print axioms FourSquareRefinement.Sector.unimodular
#print axioms FourSquareRefinement.Sector.Apos
#print axioms FourSquareRefinement.Sector.solution
#print axioms FourSquareRefinement.Sector.two_divides
#print axioms FourSquareRefinement.Sector.divisibility
#print axioms FourSquareRefinement.Sector.primitive_good
#print axioms FourSquareRefinement.Sector.prime_component
#print axioms FourSquareRefinement.Sector.first_component
#print axioms FourSquareRefinement.Sector.component
#print axioms FourSquareRefinement.Sector.fits_allowed
#print axioms FourSquareRefinement.Sector.sector
#print axioms FourSquareRefinement.Avoid.in_line
#print axioms FourSquareRefinement.Avoid.entries
#print axioms FourSquareRefinement.Avoid.imag
#print axioms FourSquareRefinement.Avoid.from_bad
#print axioms FourSquareRefinement.Avoid.root_cases
#print axioms FourSquareRefinement.Avoid.roots
#print axioms FourSquareRefinement.Avoid.res_pos
#print axioms FourSquareRefinement.Avoid.constraint
#print axioms FourSquareRefinement.Avoid.res_div
#print axioms FourSquareRefinement.Avoid.collision
#print axioms FourSquareRefinement.Avoid.twice
#print axioms FourSquareRefinement.Avoid.vanishing
#print axioms FourSquareRefinement.Avoid.card4
#print axioms FourSquareRefinement.Avoid.choice
#print axioms FourSquareRefinement.Avoid.bad_congr
#print axioms FourSquareRefinement.Avoid.avoid
#print axioms FourSquareRefinement.Avoid.large
#print axioms FourSquareRefinement.Avoid.round_sqrt
#print axioms FourSquareRefinement.Avoid.close_pos
#print axioms FourSquareRefinement.Avoid.close
#print axioms FourSquareRefinement.Avoid.extend
#print axioms FourSquareRefinement.Avoid.mix
#print axioms FourSquareRefinement.Avoid.bad_scale
#print axioms FourSquareRefinement.Avoid.bad_mix
#print axioms FourSquareRefinement.Avoid.normalize
#print axioms FourSquareRefinement.Avoid.shrink
#print axioms FourSquareRefinement.Avoid.wide
#print axioms FourSquareRefinement.Avoid.wide_allowed
#print axioms FourSquareRefinement.Avoid.clean_of
#print axioms FourSquareRefinement.Avoid.sign_of_wide
#print axioms FourSquareRefinement.Avoid.ready.good
#print axioms FourSquareRefinement.Avoid.iff_ready
#print axioms FourSquareRefinement.Avoid.polar_one
#print axioms FourSquareRefinement.Avoid.polar_two
#print axioms FourSquareRefinement.Avoid.unit_z
#print axioms FourSquareRefinement.Avoid.local_test
#print axioms FourSquareRefinement.Avoid.test_congr
#print axioms FourSquareRefinement.Avoid.crt_test
#print axioms FourSquareRefinement.Avoid.test_scale
#print axioms FourSquareRefinement.Avoid.test_mix
#print axioms FourSquareRefinement.Avoid.wide_test
#print axioms FourSquareRefinement.Avoid.choose_wide
#print axioms FourSquareRefinement.Avoid.smaller_allowed
#print axioms FourSquareRefinement.Sector.cost_scale
#print axioms FourSquareRefinement.Sector.cancel_cost
#print axioms FourSquareRefinement.Sector.get_left
#print axioms FourSquareRefinement.Sector.fits_smaller
#print axioms FourSquareRefinement.Avoid.pureTest.good
#print axioms FourSquareRefinement.Avoid.necessary
#print axioms FourSquareRefinement.Avoid.pure_iff
#print axioms FourSquareRefinement.Stepanov.twice
#print axioms FourSquareRefinement.Stepanov.drop
#print axioms FourSquareRefinement.Stepanov.multiplicity
#print axioms FourSquareRefinement.Stepanov.count
#print axioms FourSquareRefinement.Stepanov.wt_inj
#print axioms FourSquareRefinement.Stepanov.split_term
#print axioms FourSquareRefinement.Stepanov.order_eq
#print axioms FourSquareRefinement.Stepanov.order_lt
#print axioms FourSquareRefinement.Stepanov.blend_ne
#print axioms FourSquareRefinement.Stepanov.blend_le
#print axioms FourSquareRefinement.Stepanov.term_le
#print axioms FourSquareRefinement.Stepanov.turn_le
#print axioms FourSquareRefinement.Stepanov.turn_many
#print axioms FourSquareRefinement.Stepanov.prod_rule
#print axioms FourSquareRefinement.Stepanov.turn_deriv
#print axioms FourSquareRefinement.Stepanov.iter_step
#print axioms FourSquareRefinement.Stepanov.iter_term
#print axioms FourSquareRefinement.Stepanov.iter_blend
#print axioms FourSquareRefinement.Stepanov.row_le
#print axioms FourSquareRefinement.Stepanov.row_eval
#print axioms FourSquareRefinement.Stepanov.choose_coeff
#print axioms FourSquareRefinement.Stepanov.point_count
#print axioms FourSquareRefinement.Stepanov.params
#print axioms FourSquareRefinement.Stepanov.numeric
#print axioms FourSquareRefinement.Stepanov.upper
#print axioms FourSquareRefinement.Moment.chi_mul
#print axioms FourSquareRefinement.Moment.chi_zero
#print axioms FourSquareRefinement.Moment.cases'
#print axioms FourSquareRefinement.Moment.abs_le
#print axioms FourSquareRefinement.Moment.chi_eq_zero
#print axioms FourSquareRefinement.Moment.sum_estimate
#print axioms FourSquareRefinement.Moment.chi_power
#print axioms FourSquareRefinement.Moment.complete_sum
#print axioms FourSquareRefinement.Moment.single
#print axioms FourSquareRefinement.Moment.trivial_corr
#print axioms FourSquareRefinement.Moment.perm1
#print axioms FourSquareRefinement.Moment.perm2
#print axioms FourSquareRefinement.Moment.perm3
#print axioms FourSquareRefinement.Moment.mixed
#print axioms FourSquareRefinement.Moment.tie_nonneg
#print axioms FourSquareRefinement.Moment.estimate
#print axioms FourSquareRefinement.Moment.expand
#print axioms FourSquareRefinement.Moment.move
#print axioms FourSquareRefinement.Moment.tie_sum
#print axioms FourSquareRefinement.Moment.triple
#print axioms FourSquareRefinement.Moment.fourth
#print axioms FourSquareRefinement.Moment.cauchy
#print axioms FourSquareRefinement.Moment.power_trick
#print axioms FourSquareRefinement.Moment.mean
#print axioms FourSquareRefinement.Window.zn_prod
#print axioms FourSquareRefinement.Window.pt_prod
#print axioms FourSquareRefinement.Window.pt_add
#print axioms FourSquareRefinement.Window.pt_norm
#print axioms FourSquareRefinement.Window.i_pow
#print axioms FourSquareRefinement.Window.conjugate
#print axioms FourSquareRefinement.Window.small_eq
#print axioms FourSquareRefinement.Window.box_bound
#print axioms FourSquareRefinement.Window.bound_norm
#print axioms FourSquareRefinement.Window.prod_bound
#print axioms FourSquareRefinement.Window.bounded_inj
#print axioms FourSquareRefinement.Window.box_nonzero
#print axioms FourSquareRefinement.Window.pow_norm
#print axioms FourSquareRefinement.Window.square_of_norm
#print axioms FourSquareRefinement.Window.elt_ne
#print axioms FourSquareRefinement.Window.ratio_inj
#print axioms FourSquareRefinement.Window.box_zn
#print axioms FourSquareRefinement.Window.few_drops
#print axioms FourSquareRefinement.Window.keep_sub
#print axioms FourSquareRefinement.Window.loss
#print axioms FourSquareRefinement.Window.box_card
#print axioms FourSquareRefinement.Window.shift_inj
#print axioms FourSquareRefinement.Window.field_card
#print axioms FourSquareRefinement.Window.block_bound
#print axioms FourSquareRefinement.Window.from_block
#print axioms FourSquareRefinement.Window.sum_blocks
#print axioms FourSquareRefinement.Window.sum_at
#print axioms FourSquareRefinement.Window.triple_bound
#print axioms FourSquareRefinement.Window.sum_lower
#print axioms FourSquareRefinement.Window.gap_real
#print axioms FourSquareRefinement.Window.many
#print axioms FourSquareRefinement.Window.pool_spec
#print axioms FourSquareRefinement.Window.lump
#print axioms FourSquareRefinement.Window.zero_three
#print axioms FourSquareRefinement.Window.lump_one
#print axioms FourSquareRefinement.Window.prime_sum
#print axioms FourSquareRefinement.Window.other_sum
#print axioms FourSquareRefinement.Window.pool_lower
#print axioms FourSquareRefinement.Window.pool_count
#print axioms FourSquareRefinement.Window.make_supply
#print axioms FourSquareRefinement.Window.inner_mem
#print axioms FourSquareRefinement.Window.inner_sub
#print axioms FourSquareRefinement.Window.inner_size
#print axioms FourSquareRefinement.Window.parameter
#print axioms FourSquareRefinement.Window.giant
#print axioms FourSquareRefinement.Window.param_log
#print axioms FourSquareRefinement.Window.power_room
#print axioms FourSquareRefinement.Window.margin
#print axioms FourSquareRefinement.Window.pay
#print axioms FourSquareRefinement.Window.field_exists
#print axioms FourSquareRefinement.Window.full_count
#print axioms FourSquareRefinement.Window.cover
#print axioms FourSquareRefinement.Window.cost_all
#print axioms FourSquareRefinement.Window.final_gap
#print axioms FourSquareRefinement.Window.new_prime
#print axioms FourSquareRefinement.Window.gain
#print axioms FourSquareRefinement.Window.saving
#print axioms FourSquareRefinement.Window.prime_bound
#print axioms FourSquareRefinement.Window.root_bound
#print axioms FourSquareRefinement.High.term_le
#print axioms FourSquareRefinement.High.turn_le
#print axioms FourSquareRefinement.High.turn_many
#print axioms FourSquareRefinement.High.row_le
#print axioms FourSquareRefinement.High.point_count
#print axioms FourSquareRefinement.High.params
#print axioms FourSquareRefinement.High.numeric
#print axioms FourSquareRefinement.High.upper
#print axioms FourSquareRefinement.High.complete
#print axioms FourSquareRefinement.High.chi_prod
#print axioms FourSquareRefinement.High.singleton_bound
#print axioms FourSquareRefinement.High.diag_card
#print axioms FourSquareRefinement.High.small_range
#print axioms FourSquareRefinement.High.heavy
#print axioms FourSquareRefinement.High.expend
#print axioms FourSquareRefinement.High.expand_power
#print axioms FourSquareRefinement.High.crude
#print axioms FourSquareRefinement.High.raw
#print axioms FourSquareRefinement.High.moment
#print axioms FourSquareRefinement.High.power_trick
#print axioms FourSquareRefinement.High.mean
#print axioms FourSquareRefinement.High.sum_blocks
#print axioms FourSquareRefinement.High.many
#print axioms FourSquareRefinement.High.pool_count
#print axioms FourSquareRefinement.High.make_supply
#print axioms FourSquareRefinement.High.initial
#print axioms FourSquareRefinement.High.parameter
#print axioms FourSquareRefinement.High.giant
#print axioms FourSquareRefinement.High.param_log
#print axioms FourSquareRefinement.High.power_room
#print axioms FourSquareRefinement.High.margin
#print axioms FourSquareRefinement.High.pay
#print axioms FourSquareRefinement.High.full_count
#print axioms FourSquareRefinement.High.gain
#print axioms FourSquareRefinement.High.saving
#print axioms FourSquareRefinement.High.prime_bound
#print axioms FourSquareRefinement.Shortest.cubic
#print axioms FourSquareRefinement.Shortest.no_angle
#print axioms FourSquareRefinement.Shortest.pos_left
#print axioms FourSquareRefinement.Shortest.ray_self
#print axioms FourSquareRefinement.Shortest.ray_turn
#print axioms FourSquareRefinement.Shortest.ray_trans
#print axioms FourSquareRefinement.Shortest.ray_norm
#print axioms FourSquareRefinement.Shortest.ray_reverse
#print axioms FourSquareRefinement.Shortest.small_lt
#print axioms FourSquareRefinement.Shortest.auto_cone
#print axioms FourSquareRefinement.Shortest.Setup.least_norm
#print axioms FourSquareRefinement.Shortest.Setup.exact_cone
#print axioms FourSquareRefinement.Shortest.Setup.exact_norm
#print axioms FourSquareRefinement.Shortest.Setup.pair
#print axioms FourSquareRefinement.Shortest.Setup.left_pos
#print axioms FourSquareRefinement.Shortest.energy_symm
#print axioms FourSquareRefinement.Shortest.energy_norm
#print axioms FourSquareRefinement.Shortest.energy_lt
#print axioms FourSquareRefinement.Shortest.null_diff
#print axioms FourSquareRefinement.Shortest.diff_pos
#print axioms FourSquareRefinement.Shortest.pos_norm
#print axioms FourSquareRefinement.Shortest.span_identity
#print axioms FourSquareRefinement.Shortest.Setup.different
#print axioms FourSquareRefinement.Shortest.Setup.least_plus
#print axioms FourSquareRefinement.Shortest.Setup.range_norm
#print axioms FourSquareRefinement.Shortest.move
#print axioms FourSquareRefinement.Shortest.Setup.scaled
#print axioms FourSquareRefinement.Shortest.Setup.step
#print axioms FourSquareRefinement.Shortest.Setup.triangle
#print axioms FourSquareRefinement.Shortest.Setup.ordered
#print axioms FourSquareRefinement.Shortest.Setup.order_or
#print axioms FourSquareRefinement.Shortest.Setup.no_chain
#print axioms FourSquareRefinement.Shortest.Setup.duplicate
#print axioms FourSquareRefinement.Shortest.Setup.at_most_two
#print axioms FourSquareRefinement.Shortest.low_energy
#print axioms FourSquareRefinement.Shortest.unscale_cone
#print axioms FourSquareRefinement.Shortest.Setup.no_short
#print axioms FourSquareRefinement.Shortest.Setup.mod_zero
#print axioms FourSquareRefinement.Shortest.Setup.positive_sat
#print axioms FourSquareRefinement.Shortest.Setup.saturated
#print axioms FourSquareRefinement.Shortest.fixed_pair
#print axioms FourSquareRefinement.Shortest.cramer
#print axioms FourSquareRefinement.Shortest.ray_large
#print axioms FourSquareRefinement.Shortest.Setup.det_dvd
#print axioms FourSquareRefinement.Shortest.Setup.det_prime
#print axioms FourSquareRefinement.Shortest.Setup.det_unit
#print axioms FourSquareRefinement.Shortest.Setup.exact_det
#print axioms FourSquareRefinement.Shortest.Setup.abs_dot
#print axioms FourSquareRefinement.Shortest.Setup.double
#print axioms FourSquareRefinement.Shortest.three_bits
#print axioms FourSquareRefinement.Shortest.coord_bits
#print axioms FourSquareRefinement.Shortest.not_two
#print axioms FourSquareRefinement.Shortest.opposite
#print axioms FourSquareRefinement.Clifford.no_thirteen
#print axioms FourSquareRefinement.Shortest.Setup.restriction
#print axioms FourSquareRefinement.Shortest.Setup.unique
#print axioms FourSquareRefinement.Avoid.strict_pos
#print axioms FourSquareRefinement.Avoid.strict_close
#print axioms FourSquareRefinement.Avoid.res_strict
#print axioms FourSquareRefinement.Avoid.strict_wide
#print axioms FourSquareRefinement.Avoid.of_strict
#print axioms FourSquareRefinement.Avoid.nonsq
#print axioms FourSquareRefinement.Avoid.all_iff
#print axioms FourSquareRefinement.Minimum.middle
#print axioms FourSquareRefinement.Minimum.stable
#print axioms FourSquareRefinement.Minimum.rotate
#print axioms FourSquareRefinement.Minimum.sq_one
#print axioms FourSquareRefinement.Minimum.bounded
#print axioms FourSquareRefinement.Minimum.along
#print axioms FourSquareRefinement.Minimum.Result.return_step
#print axioms FourSquareRefinement.Minimum.algorithm
#print axioms FourSquareRefinement.Minimum.gap
#print axioms FourSquareRefinement.Minimum.test_result
#print axioms FourSquareRefinement.Minimum.small_rep
#print axioms FourSquareRefinement.Minimum.inherit_allowed
#print axioms FourSquareRefinement.Minimum.extract
#print axioms FourSquareRefinement.Minimum.of_pure
#print axioms FourSquareRefinement.Minimum.test.good
#print axioms FourSquareRefinement.Minimum.iff_test
#print axioms FourSquareRefinement.Minimum.ratio_eq
#print axioms FourSquareRefinement.Minimum.valid_iff
#print axioms FourSquareRefinement.Minimum.criterion
#print axioms FourSquareRefinement.River.invariant
#print axioms FourSquareRefinement.River.invariant_run
#print axioms FourSquareRefinement.River.invariant_start
#print axioms FourSquareRefinement.River.append
#print axioms FourSquareRefinement.River.good_of
#print axioms FourSquareRefinement.River.score.good
#print axioms FourSquareRefinement.River.from_list
#print axioms FourSquareRefinement.River.act
#print axioms FourSquareRefinement.River.preserve
#print axioms FourSquareRefinement.River.dominates
#print axioms FourSquareRefinement.River.build
#print axioms FourSquareRefinement.River.swap
#print axioms FourSquareRefinement.River.reach_unit
#print axioms FourSquareRefinement.River.unit_of_score
#print axioms FourSquareRefinement.River.unit_abs
#print axioms FourSquareRefinement.River.unit_iff
#print axioms FourSquareRefinement.River.witness_11479
#print axioms FourSquareRefinement.River.witness_3521839
#print axioms FourSquareRefinement.River.witness_4408879
#print axioms FourSquareRefinement.River.aligned_step
#print axioms FourSquareRefinement.River.ordered_step
#print axioms FourSquareRefinement.River.run_order
#print axioms FourSquareRefinement.River.aligned_run
#print axioms FourSquareRefinement.River.final_bound
#print axioms FourSquareRefinement.River.before_bound
#print axioms FourSquareRefinement.River.label_inj
#print axioms FourSquareRefinement.River.interval_mem
#print axioms FourSquareRefinement.River.label_mem
#print axioms FourSquareRefinement.River.count
#print axioms FourSquareRefinement.River.prefix_bound
#print axioms FourSquareRefinement.River.minimal_prefix
#print axioms FourSquareRefinement.River.length_bound
#print axioms FourSquareRefinement.River.finite_iff
#print axioms FourSquareRefinement.River.track
#print axioms FourSquareRefinement.River.success.negate
#print axioms FourSquareRefinement.River.restore
#print axioms FourSquareRefinement.River.prior_disc
#print axioms FourSquareRefinement.River.success.prior_ok
#print axioms FourSquareRefinement.River.nonzero
#print axioms FourSquareRefinement.River.opposite_start
#print axioms FourSquareRefinement.River.descend
#print axioms FourSquareRefinement.River.start_exists
#print axioms FourSquareRefinement.River.previous
#print axioms FourSquareRefinement.River.step_inj
#print axioms FourSquareRefinement.River.prev_inj
#print axioms FourSquareRefinement.River.winner_bound
#print axioms FourSquareRefinement.River.finite_winners
#print axioms FourSquareRefinement.River.prev_surj
#print axioms FourSquareRefinement.River.forward
#print axioms FourSquareRefinement.River.small_of_min
#print axioms FourSquareRefinement.River.small_exists
#print axioms FourSquareRefinement.River.Traverse.before_bound
#print axioms FourSquareRefinement.River.Traverse.prefix_bound
#print axioms FourSquareRefinement.River.Traverse.minimal_prefix
#print axioms FourSquareRefinement.River.Traverse.length_bound
#print axioms FourSquareRefinement.River.Traverse.finite_iff
#print axioms FourSquareRefinement.River.small_bound
#print axioms FourSquareRefinement.River.model.good
#print axioms FourSquareRefinement.River.model_iff
#print axioms FourSquareRefinement.River.unit_sufficient
#print axioms FourSquareRefinement.River.peak_of_max
#print axioms FourSquareRefinement.River.peak_exists
#print axioms FourSquareRefinement.River.peak_bounds
#print axioms FourSquareRefinement.River.bounded_iff
#print axioms FourSquareRefinement.PivotMin.disc
#print axioms FourSquareRefinement.PivotMin.sub
#print axioms FourSquareRefinement.PivotMin.shift
#print axioms FourSquareRefinement.PivotMin.center_signed
#print axioms FourSquareRefinement.PivotMin.negative
#print axioms FourSquareRefinement.PivotMin.gap
#print axioms FourSquareRefinement.PivotMin.minimal
#print axioms FourSquareRefinement.PivotMin.dichotomy
#print axioms FourSquareRefinement.PivotMin.five
#print axioms FourSquareRefinement.PivotMin.bound
#print axioms FourSquareRefinement.PivotMin.small_fits
#print axioms FourSquareRefinement.PivotMin.product_det
#print axioms FourSquareRefinement.PivotMin.inv_det
#print axioms FourSquareRefinement.PivotMin.recover
#print axioms FourSquareRefinement.PivotMin.triangle
#print axioms FourSquareRefinement.PivotMin.scaled_change
#print axioms FourSquareRefinement.PivotMin.basis_change
#print axioms FourSquareRefinement.PivotMin.discriminant
#print axioms FourSquareRefinement.PivotMin.convert
#print axioms FourSquareRefinement.PivotMin.reverse_change
#print axioms FourSquareRefinement.PivotMin.triangular.good
#print axioms FourSquareRefinement.PivotMin.triangular_iff
#print axioms FourSquareRefinement.PivotMin.change_step
#print axioms FourSquareRefinement.PivotMin.build_action
#print axioms FourSquareRefinement.PivotMin.agree
#print axioms FourSquareRefinement.PivotMin.abs_action
#print axioms FourSquareRefinement.PivotMin.reach
#print axioms FourSquareRefinement.PivotMin.search_iff
