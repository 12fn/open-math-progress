import front
namespace A401895.Prefix
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

theorem finite_purity48 : (frontier 47).all (fun p => pureBlocks 8 p.u p.v ||
    !(alive 155 (10^48) p)) = true := by decide +kernel

end A401895.Prefix
