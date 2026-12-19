import Bounds
import Blob
namespace Rainbow
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def root20 : State 2 := ![4, 4, 4, 2, 0, 2]
def root21 : State 2 := ![0, 1, 4, 1, 0, 2]
def perm20 : D 2 → D 2 := ![0, 1, 2, 3, 4]
def perm21 : D 2 → D 2 := ![1, 0, 2, 4, 3]
def perms2 := [perm20, perm21]
theorem perms2Ok : ∀ g ∈ perms2, ∃ h, InverseAuto g h := by
  intro g h; simp only [perms2,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact ⟨perm20,by decide +kernel⟩
  · exact ⟨perm21,by decide +kernel⟩
def roots2 := [root20, root21]
def cut2 := roots2.flatMap (orbit perms2)
end Rainbow
