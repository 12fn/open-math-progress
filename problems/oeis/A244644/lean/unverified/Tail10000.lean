import Exact
import Large10000

namespace ArchimedesCount
open OMA.S_oeis_a244644

theorem main_iff_remaining_crossings : (type_of% @OMA.S_oeis_a244644.main) ↔
    ∀ n : ℕ, 10^10000 < n → cutoff (K n) < (4:ℝ)^(K n)-A*10^n := by
  rw [main_iff_all_good]
  constructor
  · exact fun h n _ => (good_iff_cutoff n _).mp (h n)
  · intro h n
    rcases le_or_gt n (10^10000) with hn | hn
    · exact (count_eq_iff_good n).mp (floor_through_ten_pow_10000 n hn)
    · exact (good_iff_cutoff n _).mpr (h n hn)

end ArchimedesCount
