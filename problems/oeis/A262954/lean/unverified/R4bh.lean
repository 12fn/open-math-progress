import R4bg
open OMA.S_oeis_a262954
namespace A262954
namespace Moments
open Finset Sift
open SplitSieve hiding scale
open Straight hiding pool scale
open RedLog (pool mem_pool pool_sub scale factors rate negRate mu)
open A262954.Uniform (roots roots_ok)
open scoped Classical
noncomputable section
variable {n i p q j k K J r H M X Y b W N : ℕ} {S T d e : Finset ℕ} {t u : ℝ}

open Wave
variable {h v m : ℕ}

def character (N h v : ℕ) := Wave.e ((h:ℝ)*v/N)

theorem char_norm (N h v : ℕ) : ‖character N h v‖ = 1 := e_norm _

theorem char_ortho (hb : b < N) (hv : v < N) :
    ∑ h ∈ range N, character N h v * Wave.e (-((h:ℝ)*b/N)) =
      if v = b then (N:ℂ) else 0 := by
  have he : v ≡ b [MOD N] ↔ v=b :=
    ⟨fun h => h.eq_of_lt_of_lt hv hb,fun h => h ▸ Nat.ModEq.refl _⟩
  have ht := ortho (by omega : 0 < N) v b
  simp only [he] at ht
  rw [← ht]
  refine sum_congr rfl fun h _ => ?_
  rw [character,← e_add]
  congr 1
  ring

def binPart {α : Type} (T : Finset α) (g : α → ℕ) (b : ℕ)
    (f : α → Input → ℂ) (a : Input) := ∑ d ∈ T with g d = b, f d a

def fourier {α : Type} (T : Finset α) (g : α → ℕ) (N h : ℕ)
    (f : α → Input → ℂ) (a : Input) :=
  ∑ d ∈ T, f d a * character N h (g d)

theorem recover {α : Type} (T : Finset α) (g : α → ℕ)
    (hg : ∀ d ∈ T, g d < N) (hb : b < N) (f : α → Input → ℂ) (a : Input) :
    (N:ℂ)*binPart T g b f a =
      ∑ h ∈ range N, Wave.e (-((h:ℝ)*b/N))*fourier T g N h f a := by
  simp only [binPart,sum_filter,fourier,mul_sum]
  rw [sum_comm (s:=range N)]
  refine sum_congr rfl fun d hd => ?_
  have he := char_ortho hb (hg d hd)
  simp only [show ∀ h : ℕ, Wave.e (-((h:ℝ)*b/N)) * (f d a * character N h (g d)) =
    character N h (g d) * Wave.e (-((h:ℝ)*b/N)) * f d a from fun h => by ring,← sum_mul,he]
  split <;> simp


theorem single_mode {α : Type} (T : Finset α) (g : α → ℕ)
    (hg : ∀ d ∈ T, g d < N) (hb : b < N) (f : α → Input → ℂ) (n H r : ℕ) :
    ∃ h < N, ‖gap n H r (binPart T g b f)‖ ≤ ‖gap n H r (fourier T g N h f)‖ := by
  let c := fun h : ℕ => Wave.e (-((h:ℝ)*b/N))
  have he := gap_same (recover T g hg hb f) n H r
  simp_rw [gap_sum,gap_mul] at he
  obtain ⟨h,hh,hu⟩ := pick (by omega : 0 < N)
    (fun h => c h * gap n H r (fourier T g N h f))
  refine ⟨h,hh,le_of_mul_le_mul_left ?_ (by exact_mod_cast (show 0 < N by omega) : (0:ℝ)<N)⟩
  unfold c at hu
  rw [← he,_root_.norm_mul,Complex.norm_natCast,_root_.norm_mul,Wave.e_norm,one_mul] at hu
  exact hu


def fixed (n k : ℕ) := (ground n).powerset.filter fun d => d.card=k

theorem fixed_sub (hk : k ≤ J) (hd : d ∈ fixed n k) : d ∈ first (ground n) J :=
  mem_filter.mpr ⟨(mem_filter.mp hd).1,(mem_filter.mp hd).2.le.trans hk⟩

def coeff (d : Finset ℕ) (a : Input) := (w a d : ℂ)

def slice (n J k h : ℕ) :=
  fourier (fixed n k) (bin n J k) (period n J) h coeff

theorem tile_part (n J k b : ℕ) :
    tile n J k b = binPart (fixed n k) (bin n J k) b coeff := by
  funext a
  simp only [tile,term,Complex.ofReal_sum,cell,binPart,fixed,coeff]

theorem choose_slice (hk : k ≤ J) (hb : b < period n J) (H r : ℕ) :
    ∃ h < period n J, ‖gap n H r (tile n J k b)‖ ≤ ‖gap n H r (slice n J k h)‖ := by
  rw [tile_part]
  exact single_mode _ _ (fun d hd => bin_lt (fixed_sub hk hd) _) hb _ n H r

end
end Moments


end A262954
