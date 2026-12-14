import LargeCert
import SmoothCover

namespace A211384Partial
open OMA.S_oeis_a211384

theorem classification_thirteen_smooth (i j k l h n : ℕ) (hn : 1<n) (hc : ¬ n.Prime)
    (hi : n = 3^i*5^j*7^k*11^l*13^h ∨ n = 3^i*5^j*7^k*11^l*13^h + 1) :
    a n = a (n-1)+1 ↔ n=10 ∨ n=25 :=
  smooth_classification_from_checks
    (fun _ hd => A211384Certificate.three_dvd_witness hd)
    (fun _ => A211384Certificate.checked_through_31214) i j k l h n hn hc hi

end A211384Partial
