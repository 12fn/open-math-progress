import Witnesses
import Upper
import Dag6
import Dag7
namespace OOC

theorem exact173 : Maximum 173 6 9 :=
  ⟨lower173,upperBound (m := 8) upper6 (by decide) (by decide) (by decide) (by decide)⟩

theorem exact174 : Maximum 174 6 9 :=
  ⟨lower174,upperBound (m := 8) upper6 (by decide) (by decide) (by decide) (by decide)⟩

theorem exact175 : Maximum 175 6 9 :=
  ⟨lower175,upperBound (m := 8) upper6 (by decide) (by decide) (by decide) (by decide)⟩

theorem exact176 : Maximum 176 6 9 :=
  ⟨lower176,upperBound (m := 8) upper6 (by decide) (by decide) (by decide) (by decide)⟩

theorem exact177 : Maximum 177 6 9 :=
  ⟨lower177,upperBound (m := 8) upper6 (by decide) (by decide) (by decide) (by decide)⟩

theorem exact178 : Maximum 178 6 9 :=
  ⟨lower178,upperBound (m := 8) upper6 (by decide) (by decide) (by decide) (by decide)⟩

theorem exact179 : Maximum 179 6 9 :=
  ⟨lower179,upperBound (m := 8) upper6 (by decide) (by decide) (by decide) (by decide)⟩

theorem exact163 : Maximum 163 7 6 :=
  ⟨lower163,upperBound (m := 11) upper7 (by decide) (by decide) (by decide) (by decide)⟩

theorem exact164 : Maximum 164 7 6 :=
  ⟨lower164,upperBound (m := 11) upper7 (by decide) (by decide) (by decide) (by decide)⟩

theorem exact165 : Maximum 165 7 6 :=
  ⟨lower165,upperBound (m := 11) upper7 (by decide) (by decide) (by decide) (by decide)⟩

theorem exact166 : Maximum 166 7 6 :=
  ⟨lower166,upperBound (m := 11) upper7 (by decide) (by decide) (by decide) (by decide)⟩

theorem exact167 : Maximum 167 7 6 :=
  ⟨lower167,upperBound (m := 11) upper7 (by decide) (by decide) (by decide) (by decide)⟩

theorem twelve :
    Maximum 173 6 9 ∧
    Maximum 174 6 9 ∧
    Maximum 175 6 9 ∧
    Maximum 176 6 9 ∧
    Maximum 177 6 9 ∧
    Maximum 178 6 9 ∧
    Maximum 179 6 9 ∧
    Maximum 163 7 6 ∧
    Maximum 164 7 6 ∧
    Maximum 165 7 6 ∧
    Maximum 166 7 6 ∧
    Maximum 167 7 6 :=
  ⟨exact173, exact174, exact175, exact176, exact177, exact178, exact179, exact163, exact164, exact165, exact166, exact167⟩

#print axioms twelve
end OOC
