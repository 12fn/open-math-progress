import Pack
namespace TernaryBound

def rad : ℕ := 2^1200
def table (k : ℕ) := pack rad 1801 0 * (1+rad+rad^2)^k
def record (x : ℕ) := (table 744 >>> (1200*x)) % rad

def check_record (x : ℕ) : Bool :=
  decide (100 * record x * 8^1500 * 7^x ≤ 23 * 169^750 * 8^x)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
lemma valid_record : (List.range 1801).all check_record = true := by decide +kernel

