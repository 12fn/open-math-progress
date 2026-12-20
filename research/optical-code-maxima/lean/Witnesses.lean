import Lower
namespace OOC
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

def W173 : List Raw := [[11, 50, 53, 120, 123, 162], [58, 74, 81, 92, 99, 115], [47, 49, 77, 96, 124, 126], [16, 70, 79, 94, 103, 157], [40, 45, 80, 93, 128, 133], [4, 41, 72, 101, 132, 169], [5, 57, 61, 112, 116, 168], [19, 25, 46, 127, 148, 154], [6, 52, 78, 95, 121, 167]]
theorem check173 : verify 173 6 W173 = true := by decide +kernel
theorem lower173 : ∃ C : Code 173, Ooc 6 C ∧ C.card = 9 :=
  ⟨family 173 W173, verify_sound (by decide) check173⟩

def W174 : List Raw := [[12, 22, 85, 90, 153, 163], [4, 21, 68, 107, 154, 171], [2, 14, 48, 127, 161, 173], [4, 15, 66, 108, 159, 170], [1, 54, 68, 106, 120, 173], [57, 63, 85, 89, 111, 117], [33, 42, 58, 117, 133, 142], [9, 22, 67, 107, 152, 165], [49, 69, 70, 105, 106, 126]]
theorem check174 : verify 174 6 W174 = true := by decide +kernel
theorem lower174 : ∃ C : Code 174, Ooc 6 C ∧ C.card = 9 :=
  ⟨family 174 W174, verify_sound (by decide) check174⟩

def W175 : List Raw := [[17, 18, 33, 142, 157, 158], [15, 29, 32, 143, 146, 160], [21, 41, 81, 94, 134, 154], [47, 54, 72, 103, 121, 128], [3, 66, 68, 107, 109, 172], [45, 73, 78, 97, 102, 130], [38, 60, 83, 92, 115, 137], [36, 44, 48, 127, 131, 139], [39, 50, 77, 98, 125, 136]]
theorem check175 : verify 175 6 W175 = true := by decide +kernel
theorem lower175 : ∃ C : Code 175, Ooc 6 C ∧ C.card = 9 :=
  ⟨family 175 W175, verify_sound (by decide) check175⟩

def W176 : List Raw := [[23, 30, 57, 119, 146, 153], [4, 46, 47, 129, 130, 172], [13, 19, 29, 148, 158, 164], [30, 50, 78, 99, 127, 147], [28, 37, 82, 95, 140, 149], [8, 74, 79, 98, 103, 169], [38, 68, 82, 94, 108, 138], [6, 58, 80, 97, 119, 171], [16, 49, 52, 124, 127, 160]]
theorem check176 : verify 176 6 W176 = true := by decide +kernel
theorem lower176 : ∃ C : Code 176, Ooc 6 C ∧ C.card = 9 :=
  ⟨family 176 W176, verify_sound (by decide) check176⟩

def W177 : List Raw := [[7, 22, 52, 125, 155, 170], [21, 42, 55, 122, 135, 156], [20, 75, 86, 91, 102, 157], [1, 27, 63, 114, 150, 176], [9, 47, 69, 108, 130, 168], [68, 76, 77, 100, 101, 109], [60, 64, 70, 107, 113, 117], [34, 51, 54, 123, 126, 143], [6, 25, 71, 106, 152, 171]]
theorem check177 : verify 177 6 W177 = true := by decide +kernel
theorem lower177 : ∃ C : Code 177, Ooc 6 C ∧ C.card = 9 :=
  ⟨family 177 W177, verify_sound (by decide) check177⟩

def W178 : List Raw := [[22, 31, 41, 137, 147, 156], [23, 66, 72, 107, 113, 156], [4, 15, 52, 127, 164, 175], [33, 46, 48, 131, 133, 146], [46, 51, 76, 102, 127, 132], [40, 78, 79, 100, 101, 139], [4, 16, 20, 158, 162, 174], [2, 56, 73, 106, 123, 177], [23, 54, 82, 96, 124, 155]]
theorem check178 : verify 178 6 W178 = true := by decide +kernel
theorem lower178 : ∃ C : Code 178, Ooc 6 C ∧ C.card = 9 :=
  ⟨family 178 W178, verify_sound (by decide) check178⟩

def W179 : List Raw := [[44, 50, 55, 124, 129, 135], [20, 67, 86, 93, 112, 159], [16, 38, 79, 100, 141, 163], [56, 64, 65, 114, 115, 123], [18, 30, 34, 145, 149, 161], [54, 68, 83, 96, 111, 125], [5, 39, 70, 109, 140, 174], [1, 19, 36, 143, 160, 178], [45, 48, 78, 101, 131, 134]]
theorem check179 : verify 179 6 W179 = true := by decide +kernel
theorem lower179 : ∃ C : Code 179, Ooc 6 C ∧ C.card = 9 :=
  ⟨family 179 W179, verify_sound (by decide) check179⟩

def W163 : List Raw := [[0, 16, 75, 77, 86, 88, 147], [0, 12, 40, 67, 96, 123, 151], [0, 4, 37, 58, 105, 126, 159], [0, 18, 53, 60, 103, 110, 145], [0, 3, 22, 23, 140, 141, 160], [0, 15, 49, 66, 97, 114, 148]]
theorem check163 : verify 163 7 W163 = true := by decide +kernel
theorem lower163 : ∃ C : Code 163, Ooc 7 C ∧ C.card = 6 :=
  ⟨family 163 W163, verify_sound (by decide) check163⟩

def W164 : List Raw := [[0, 27, 30, 44, 120, 134, 137], [0, 8, 12, 47, 117, 152, 156], [0, 49, 50, 81, 83, 114, 115], [0, 11, 18, 69, 95, 146, 153], [0, 5, 43, 68, 96, 121, 159], [0, 41, 56, 62, 102, 108, 123]]
theorem check164 : verify 164 7 W164 = true := by decide +kernel
theorem lower164 : ∃ C : Code 164, Ooc 7 C ∧ C.card = 6 :=
  ⟨family 164 W164, verify_sound (by decide) check164⟩

def W165 : List Raw := [[0, 3, 36, 49, 116, 129, 162], [0, 10, 14, 78, 87, 151, 155], [0, 16, 21, 50, 115, 144, 149], [0, 60, 61, 79, 86, 104, 105], [0, 15, 38, 69, 96, 127, 150], [0, 11, 51, 59, 106, 114, 154]]
theorem check165 : verify 165 7 W165 = true := by decide +kernel
theorem lower165 : ∃ C : Code 165, Ooc 7 C ∧ C.card = 6 :=
  ⟨family 165 W165, verify_sound (by decide) check165⟩

def W166 : List Raw := [[0, 13, 31, 34, 132, 135, 153], [0, 7, 59, 78, 88, 107, 159], [0, 43, 54, 82, 84, 112, 123], [0, 20, 36, 53, 113, 130, 146], [0, 23, 32, 38, 128, 134, 143], [0, 12, 37, 79, 87, 129, 154]]
theorem check166 : verify 166 7 W166 = true := by decide +kernel
theorem lower166 : ∃ C : Code 166, Ooc 7 C ∧ C.card = 6 :=
  ⟨family 166 W166, verify_sound (by decide) check166⟩

def W167 : List Raw := [[0, 17, 28, 76, 91, 139, 150], [0, 42, 43, 47, 120, 124, 125], [0, 31, 70, 72, 95, 97, 136], [0, 12, 49, 67, 100, 118, 155], [0, 22, 30, 80, 87, 137, 145], [0, 10, 16, 19, 148, 151, 157]]
theorem check167 : verify 167 7 W167 = true := by decide +kernel
theorem lower167 : ∃ C : Code 167, Ooc 7 C ∧ C.card = 6 :=
  ⟨family 167 W167, verify_sound (by decide) check167⟩
end OOC
