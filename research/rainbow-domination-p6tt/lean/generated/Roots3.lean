import Bounds
import Blob
namespace Rainbow
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def root30 : State 3 := ![3, 2, 5, 1, 4, 0]
def root31 : State 3 := ![5, 2, 4, 1, 3, 0]
def root32 : State 3 := ![3, 2, 5, 1, 0, 0]
def root33 : State 3 := ![2, 5, 1, 4, 0, 0]
def root34 : State 3 := ![3, 1, 4, 2, 1, 0]
def root35 : State 3 := ![5, 5, 4, 1, 3, 0]
def root36 : State 3 := ![5, 2, 4, 1, 0, 0]
def root37 : State 3 := ![4, 1, 5, 2, 1, 0]
def perm30 : D 3 → D 3 := ![0, 1, 2, 3, 4, 5]
def perm31 : D 3 → D 3 := ![0, 2, 1, 3, 5, 4]
def perm32 : D 3 → D 3 := ![1, 0, 2, 4, 3, 5]
def perm33 : D 3 → D 3 := ![1, 2, 0, 4, 5, 3]
def perm34 : D 3 → D 3 := ![2, 0, 1, 5, 3, 4]
def perm35 : D 3 → D 3 := ![2, 1, 0, 5, 4, 3]
def perms3 := [perm30, perm31, perm32, perm33, perm34, perm35]
theorem perms3Ok : ∀ g ∈ perms3, ∃ h, InverseAuto g h := by
  intro g h; simp only [perms3,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨perm30,by decide +kernel⟩
  · exact ⟨perm31,by decide +kernel⟩
  · exact ⟨perm32,by decide +kernel⟩
  · exact ⟨perm34,by decide +kernel⟩
  · exact ⟨perm33,by decide +kernel⟩
  · exact ⟨perm35,by decide +kernel⟩
def roots3 := [root30, root31, root32, root33, root34, root35, root36, root37]
def cut3 := roots3.flatMap (orbit perms3)
end Rainbow
