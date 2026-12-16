import D5End
namespace RieselBatch

def lateRows : List (ℕ × ℕ) := [(415267, 3771929), (123547, 3804809), (141941, 4299438), (353159, 4331116), (252191, 5497878), (398023, 6418059), (304207, 6643565), (40597, 6808509), (402539, 7173024), (502573, 7181987), (273809, 8932416), (146561, 11280802), (9221, 11392194), (2293, 12918431), (206039, 13104952), (192971, 14773498), (93839, 15337656), (97139, 18397548), (107347, 23427517)]
set_option maxHeartbeats 0 in
theorem late_digits_ok : lateRows.all (fun p => digitFits p.1 p.2 && decide (digitDepth p.1 p.2 ≤ tuned p.1 p.2)) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem saved_iterations :
    (lateRows.map (fun p => tuned p.1 p.2 - digitDepth p.1 p.2)).sum = 6478 := by
  decide +kernel

end RieselBatch
#print axioms RieselBatch.late_digits_ok
#print axioms RieselBatch.saved_iterations
