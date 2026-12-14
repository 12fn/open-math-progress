import salvage

namespace A126326Powers
open A126326Squares (State)
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def coeff11 : State ℤ := (-1,2974816379293861,6907805548657)

def seed11_0 : State ℤ := (752, 4657238163175894, 32171295627232773786769754612)
theorem nonpower11_0 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_0 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 12 ∈ ([1,11] : List ℕ) :=
    sieve_step 11 397 12 1 12 coeff11 seed11_0 [0] [1,11]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  have h2 : k % 120 ∈ ([] : List ℕ) :=
    sieve_step 11 89 40 12 10 coeff11 seed11_0 [1,11] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h1
  simp only [List.not_mem_nil] at h2

def seed11_1 : State ℤ := (1618, 11354669850533810, 78435851401532433492519155758)
theorem nonpower11_1 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_1 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 12 ∈ ([] : List ℕ) :=
    sieve_step 11 397 12 1 12 coeff11 seed11_1 [0] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  simp only [List.not_mem_nil] at h1

def seed11_2 : State ℤ := (1968, 14372843333180996, 99284806932776527740343000980)
theorem nonpower11_2 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_2 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 30 ∈ ([] : List ℕ) :=
    sieve_step 11 331 30 1 30 coeff11 seed11_2 [0] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  simp only [List.not_mem_nil] at h1

def seed11_3 : State ℤ := (5090, 35041989510066594, 242063249588774508806401665962)
theorem nonpower11_3 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_3 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 12 ∈ ([10] : List ℕ) :=
    sieve_step 11 397 12 1 12 coeff11 seed11_3 [0] [10]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  have h2 : k % 60 ∈ ([] : List ℕ) :=
    sieve_step 11 331 30 12 5 coeff11 seed11_3 [10] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h1
  simp only [List.not_mem_nil] at h2

def seed11_4 : State ℤ := (6594, 44356465836418382, 306405840843240056379941175186)
theorem nonpower11_4 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_4 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 12 ∈ ([] : List ℕ) :=
    sieve_step 11 397 12 1 12 coeff11 seed11_4 [0] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  simp only [List.not_mem_nil] at h1

def seed11_5 : State ℤ := (15620, 108144142012846968, 747038704297567620667028843108)
theorem nonpower11_5 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_5 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 12 ∈ ([6] : List ℕ) :=
    sieve_step 11 397 12 1 12 coeff11 seed11_5 [0] [6]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  have h2 : k % 60 ∈ ([] : List ℕ) :=
    sieve_step 11 331 30 12 5 coeff11 seed11_5 [6] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h1
  simp only [List.not_mem_nil] at h2

def seed11_6 : State ℤ := (19556, 136889828679208960, 945608318163120676147714845068)
theorem nonpower11_6 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_6 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 30 ∈ ([] : List ℕ) :=
    sieve_step 11 331 30 1 30 coeff11 seed11_6 [0] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  simp only [List.not_mem_nil] at h1

def seed11_7 : State ℤ := (48364, 333746902364892692, 2305458704147168409574626038548)
theorem nonpower11_7 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_7 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 12 ∈ ([4] : List ℕ) :=
    sieve_step 11 397 12 1 12 coeff11 seed11_7 [0] [4]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  have h2 : k % 60 ∈ ([] : List ℕ) :=
    sieve_step 11 331 30 12 5 coeff11 seed11_7 [4] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h1
  simp only [List.not_mem_nil] at h2

def seed11_8 : State ℤ := (61552, 422459834037729456, 2918270385833648522334508388920)
theorem nonpower11_8 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_8 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 12 ∈ ([4] : List ℕ) :=
    sieve_step 11 397 12 1 12 coeff11 seed11_8 [0] [4]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  have h2 : k % 60 ∈ ([] : List ℕ) :=
    sieve_step 11 661 60 12 5 coeff11 seed11_8 [4] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h1
  simp only [List.not_mem_nil] at h2

def seed11_9 : State ℤ := (149028, 1029986393761040068, 7114945726307058284204564117604)
theorem nonpower11_9 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_9 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 30 ∈ ([8,18,28] : List ℕ) :=
    sieve_step 11 331 30 1 30 coeff11 seed11_9 [0] [8,18,28]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  have h2 : k % 60 ∈ ([] : List ℕ) :=
    sieve_step 11 661 60 30 2 coeff11 seed11_9 [8,18,28] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h1
  simp only [List.not_mem_nil] at h2

def seed11_10 : State ℤ := (188140, 1303766051119457988, 9006162362633299636499993807740)
theorem nonpower11_10 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_10 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 30 ∈ ([8,18,28] : List ℕ) :=
    sieve_step 11 331 30 1 30 coeff11 seed11_10 [0] [8,18,28]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  have h2 : k % 60 ∈ ([] : List ℕ) :=
    sieve_step 11 661 60 30 2 coeff11 seed11_10 [8,18,28] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h1
  simp only [List.not_mem_nil] at h2

def seed11_11 : State ℤ := (460272, 3178672112955956968, 21957648860607654965373574703184)
theorem nonpower11_11 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_11 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 12 ∈ ([6] : List ℕ) :=
    sieve_step 11 397 12 1 12 coeff11 seed11_11 [0] [6]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  have h2 : k % 60 ∈ ([] : List ℕ) :=
    sieve_step 11 661 60 12 5 coeff11 seed11_11 [6] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h1
  simp only [List.not_mem_nil] at h2

def seed11_12 : State ℤ := (583376, 4023591781031415880, 27794189632274952010042591481024)
theorem nonpower11_12 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_12 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 12 ∈ ([] : List ℕ) :=
    sieve_step 11 397 12 1 12 coeff11 seed11_12 [0] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  simp only [List.not_mem_nil] at h1

def seed11_13 : State ℤ := (1419928, 9809795996226288824, 67764163218149206248416153799688)
theorem nonpower11_13 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_13 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 30 ∈ ([0,10,20] : List ℕ) :=
    sieve_step 11 331 30 1 30 coeff11 seed11_13 [0] [0,10,20]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  have h2 : k % 60 ∈ ([] : List ℕ) :=
    sieve_step 11 661 60 30 2 coeff11 seed11_13 [0,10,20] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h1
  simp only [List.not_mem_nil] at h2

def seed11_14 : State ℤ := (1796208, 12417328098465204800, 85776487943415805521416141415168)
theorem nonpower11_14 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_14 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 60 ∈ ([] : List ℕ) :=
    sieve_step 11 661 60 1 60 coeff11 seed11_14 [0] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  simp only [List.not_mem_nil] at h1

def seed11_15 : State ℤ := (4382888, 30274307656754325384, 209129030426114915789917478176904)
theorem nonpower11_15 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_15 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 12 ∈ ([8,11] : List ℕ) :=
    sieve_step 11 397 12 1 12 coeff11 seed11_15 [0] [8,11]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  have h2 : k % 60 ∈ ([] : List ℕ) :=
    sieve_step 11 661 60 12 5 coeff11 seed11_15 [8,11] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h1
  simp only [List.not_mem_nil] at h2

def seed11_16 : State ℤ := (5549640, 38321491218817157144, 264717409690664819810002661138952)
theorem nonpower11_16 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_16 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 12 ∈ ([8] : List ℕ) :=
    sieve_step 11 397 12 1 12 coeff11 seed11_16 [0] [8]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  have h2 : k % 60 ∈ ([] : List ℕ) :=
    sieve_step 11 331 30 12 5 coeff11 seed11_16 [8] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h1
  simp only [List.not_mem_nil] at h2

def seed11_17 : State ℤ := (13524944, 93430455072501892128, 645399416003611346642752422146192)
theorem nonpower11_17 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_17 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 12 ∈ ([] : List ℕ) :=
    sieve_step 11 397 12 1 12 coeff11 seed11_17 [0] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  simp only [List.not_mem_nil] at h1

def seed11_18 : State ℤ := (17117360, 118265111269432301728, 816952391890442957685584704976528)
theorem nonpower11_18 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_18 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 12 ∈ ([] : List ℕ) :=
    sieve_step 11 397 12 1 12 coeff11 seed11_18 [0] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  simp only [List.not_mem_nil] at h1

def seed11_19 : State ℤ := (41741584, 288338548779568508144, 1991786627275383943948342449400624)
theorem nonpower11_19 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_19 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 30 ∈ ([] : List ℕ) :=
    sieve_step 11 331 30 1 30 coeff11 seed11_19 [0] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  simp only [List.not_mem_nil] at h1

def seed11_20 : State ℤ := (52840864, 364981531217202822432, 2521221446656713583568347771678528)
theorem nonpower11_20 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_20 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 12 ∈ ([8] : List ℕ) :=
    sieve_step 11 397 12 1 12 coeff11 seed11_20 [0] [8]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  have h2 : k % 120 ∈ ([] : List ℕ) :=
    sieve_step 11 89 40 12 10 coeff11 seed11_20 [8] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h1
  simp only [List.not_mem_nil] at h2

def seed11_21 : State ℤ := (128817168, 889850302535635934032, 6146912857712983442887859631032208)
theorem nonpower11_21 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_21 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 12 ∈ ([0] : List ℕ) :=
    sieve_step 11 397 12 1 12 coeff11 seed11_21 [0] [0]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  have h2 : k % 60 ∈ ([] : List ℕ) :=
    sieve_step 11 331 30 12 5 coeff11 seed11_21 [0] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h1
  simp only [List.not_mem_nil] at h2

def seed11_22 : State ℤ := (163051888, 1126380525074500537488, 7780817641493869358259029040985264)
theorem nonpower11_22 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_22 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 12 ∈ ([3] : List ℕ) :=
    sieve_step 11 397 12 1 12 coeff11 seed11_22 [0] [3]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  have h2 : k % 60 ∈ ([] : List ℕ) :=
    sieve_step 11 661 60 12 5 coeff11 seed11_22 [3] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h1
  simp only [List.not_mem_nil] at h2

def seed11_23 : State ℤ := (397550784, 2746193890044542116384, 18970173392520279968283584215374528)
theorem nonpower11_23 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_23 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 12 ∈ ([] : List ℕ) :=
    sieve_step 11 397 12 1 12 coeff11 seed11_23 [0] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  simp only [List.not_mem_nil] at h1

def seed11_24 : State ℤ := (503232512, 3476156952478947761248, 24012616285833707135420279758731584)
theorem nonpower11_24 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_24 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 30 ∈ ([] : List ℕ) :=
    sieve_step 11 331 30 1 30 coeff11 seed11_24 [0] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  simp only [List.not_mem_nil] at h1

def seed11_25 : State ℤ := (1226887072, 8475111892672490952608, 58544424961341725820221922056076640)
theorem nonpower11_25 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_25 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 12 ∈ ([] : List ℕ) :=
    sieve_step 11 397 12 1 12 coeff11 seed11_25 [0] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  simp only [List.not_mem_nil] at h1

def seed11_26 : State ℤ := (1552990848, 10727872942821492027584, 74106060244329464536739980138047168)
theorem nonpower11_26 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_26 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 30 ∈ ([0,1,3,10,11,13,20,21,23] : List ℕ) :=
    sieve_step 11 331 30 1 30 coeff11 seed11_26 [0] [0,1,3,10,11,13,20,21,23]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  have h2 : k % 120 ∈ ([] : List ℕ) :=
    sieve_step 11 89 40 30 4 coeff11 seed11_26 [0,1,3,10,11,13,20,21,23] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h1
  simp only [List.not_mem_nil] at h2

def seed11_27 : State ℤ := (3786342944, 26155298740451878502688, 180675717777338604627802461711586976)
theorem nonpower11_27 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_27 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 12 ∈ ([2] : List ℕ) :=
    sieve_step 11 397 12 1 12 coeff11 seed11_27 [0] [2]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  have h2 : k % 60 ∈ ([] : List ℕ) :=
    sieve_step 11 331 30 12 5 coeff11 seed11_27 [2] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h1
  simp only [List.not_mem_nil] at h2

def seed11_28 : State ℤ := (4792807968, 33107612645409774025184, 228700950349006018898643021229050144)
theorem nonpower11_28 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_28 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 12 ∈ ([] : List ℕ) :=
    sieve_step 11 397 12 1 12 coeff11 seed11_28 [0] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  simp only [List.not_mem_nil] at h1

def seed11_29 : State ℤ := (11685132608, 80718657271504636583040, 557588788615003552599925443216731456)
theorem nonpower11_29 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_29 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 12 ∈ ([0,7] : List ℕ) :=
    sieve_step 11 397 12 1 12 coeff11 seed11_29 [0] [0,7]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  have h2 : k % 60 ∈ ([] : List ℕ) :=
    sieve_step 11 661 60 12 5 coeff11 seed11_29 [0,7] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h1
  simp only [List.not_mem_nil] at h2

def seed11_30 : State ℤ := (14791114304, 102174403157147620638208, 705800909103662481673405403492825792)
theorem nonpower11_30 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_30 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 12 ∈ ([] : List ℕ) :=
    sieve_step 11 397 12 1 12 coeff11 seed11_30 [0] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  simp only [List.not_mem_nil] at h1

def seed11_31 : State ℤ := (36061862848, 249108285719471805271616, 1720791598416678072070616889167657536)
theorem nonpower11_31 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_31 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 60 ∈ ([] : List ℕ) :=
    sieve_step 11 661 60 1 60 coeff11 seed11_31 [0] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  simp only [List.not_mem_nil] at h1

def seed11_32 : State ℤ := (45647478784, 315323511010291353321984, 2178193499114690109867902931625757824)
theorem nonpower11_32 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_32 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 12 ∈ ([] : List ℕ) :=
    sieve_step 11 397 12 1 12 coeff11 seed11_32 [0] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  simp only [List.not_mem_nil] at h1

def seed11_33 : State ℤ := (111291570240, 768780603044058399870016, 5310586915738693145285330627779066944)
theorem nonpower11_33 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_33 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 12 ∈ ([] : List ℕ) :=
    sieve_step 11 397 12 1 12 coeff11 seed11_33 [0] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  simp only [List.not_mem_nil] at h1

def seed11_34 : State ℤ := (140873798848, 973129409358353641146432, 6722188733946018108632141434764718528)
theorem nonpower11_34 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_34 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 12 ∈ ([] : List ℕ) :=
    sieve_step 11 397 12 1 12 coeff11 seed11_34 [0] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  simp only [List.not_mem_nil] at h1

def seed11_35 : State ℤ := (343460326656, 2372557034422994747660416, 16389162647914091473653277925795301120)
theorem nonpower11_35 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_35 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 12 ∈ ([10] : List ℕ) :=
    sieve_step 11 397 12 1 12 coeff11 seed11_35 [0] [10]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  have h2 : k % 60 ∈ ([] : List ℕ) :=
    sieve_step 11 661 60 12 5 coeff11 seed11_35 [10] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h1
  simp only [List.not_mem_nil] at h2

def seed11_36 : State ℤ := (434755284224, 3003204056443577454304384, 20745549646143471693389083789046816768)
theorem nonpower11_36 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_36 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 12 ∈ ([8] : List ℕ) :=
    sieve_step 11 397 12 1 12 coeff11 seed11_36 [0] [8]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  have h2 : k % 60 ∈ ([] : List ℕ) :=
    sieve_step 11 331 30 12 5 coeff11 seed11_36 [8] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h1
  simp only [List.not_mem_nil] at h2

def seed11_37 : State ℤ := (1059963208576, 7322019909583279484257664, 50579089761949599384306644584371554944)
theorem nonpower11_37 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_37 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 30 ∈ ([] : List ℕ) :=
    sieve_step 11 331 30 1 30 coeff11 seed11_37 [0] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  simp only [List.not_mem_nil] at h1

def seed11_38 : State ℤ := (1341710806272, 9268278728299986766550528, 64023467229841635601570927453900992000)
theorem nonpower11_38 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_38 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 30 ∈ ([] : List ℕ) :=
    sieve_step 11 331 30 1 30 coeff11 seed11_38 [0] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  simp only [List.not_mem_nil] at h1

def seed11_39 : State ℤ := (3271184583296, 22596706750770421159416960, 156093656284078178372655739616366180480)
theorem nonpower11_39 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_39 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 12 ∈ ([] : List ℕ) :=
    sieve_step 11 397 12 1 12 coeff11 seed11_39 [0] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  simp only [List.not_mem_nil] at h1

def seed11_40 : State ℤ := (4140695151744, 28603114863657576068025728, 197584755576365121759433907194459814016)
theorem nonpower11_40 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_40 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 60 ∈ ([] : List ℕ) :=
    sieve_step 11 661 60 1 60 coeff11 seed11_40 [0] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  simp only [List.not_mem_nil] at h1

def seed11_41 : State ℤ := (10095301347584, 69736379071027970760543744, 481725346320126571335231501718627978496)
theorem nonpower11_41 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_41 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 12 ∈ ([] : List ℕ) :=
    sieve_step 11 397 12 1 12 coeff11 seed11_41 [0] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  simp only [List.not_mem_nil] at h1

def seed11_42 : State ℤ := (12778722960128, 88272936527627944293644800, 609772280779809842538373356626429962496)
theorem nonpower11_42 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_42 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 16 ∈ ([3,7,11,15] : List ℕ) :=
    sieve_step 11 8192 16 1 16 coeff11 seed11_42 [0] [3,7,11,15]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  have h2 : k % 240 ∈ ([] : List ℕ) :=
    sieve_step 11 331 30 16 15 coeff11 seed11_42 [3,7,11,15] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h1
  simp only [List.not_mem_nil] at h2

def seed11_43 : State ℤ := (31155414611200, 215215545325971067190240000, 1486667138252666657392472672733977569024)
theorem nonpower11_43 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_43 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 30 ∈ ([7,17,27] : List ℕ) :=
    sieve_step 11 331 30 1 30 coeff11 seed11_43 [0] [7,17,27]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  have h2 : k % 60 ∈ ([] : List ℕ) :=
    sieve_step 11 661 60 30 2 coeff11 seed11_43 [7,17,27] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h1
  simp only [List.not_mem_nil] at h2

def seed11_44 : State ℤ := (39436804914688, 272421775053286219326291456, 1881836649405396900911340487122897197056)
theorem nonpower11_44 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_44 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 12 ∈ ([] : List ℕ) :=
    sieve_step 11 397 12 1 12 coeff11 seed11_44 [0] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  simp only [List.not_mem_nil] at h1

def seed11_45 : State ℤ := (96149665446144, 664183193434513175103821056, 4588048349217683243380559873109734691072)
theorem nonpower11_45 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_45 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 12 ∈ ([] : List ℕ) :=
    sieve_step 11 397 12 1 12 coeff11 seed11_45 [0] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  simp only [List.not_mem_nil] at h1

def seed11_46 : State ℤ := (121707111366400, 840729066489769063691110656, 5807592910777302928457306586362594616064)
theorem nonpower11_46 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_46 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 16 ∈ ([] : List ℕ) :=
    sieve_step 11 8192 16 1 16 coeff11 seed11_46 [0] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  simp only [List.not_mem_nil] at h1

def seed11_47 : State ℤ := (296730386641920, 2049755810030854677447514624, 14159314558805779973660547433718123701248)
theorem nonpower11_47 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_47 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 12 ∈ ([] : List ℕ) :=
    sieve_step 11 397 12 1 12 coeff11 seed11_47 [0] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  simp only [List.not_mem_nil] at h1

def seed11_48 : State ℤ := (375603996471296, 2594599360137427116100097536, 17922987857616573775483228407963918095360)
theorem nonpower11_48 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_48 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 12 ∈ ([] : List ℕ) :=
    sieve_step 11 397 12 1 12 coeff11 seed11_48 [0] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  simp only [List.not_mem_nil] at h1

def seed11_49 : State ℤ := (915748605846016, 6325813303147819920929833472, 43697488237976959606058389014407231028736)
theorem nonpower11_49 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_49 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 16 ∈ ([] : List ℕ) :=
    sieve_step 11 8192 16 1 16 coeff11 seed11_49 [0] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  simp only [List.not_mem_nil] at h1

def seed11_50 : State ℤ := (1159162828578816, 8007271436127358048312054784, 55312674059531565462973002187132420260864)
theorem nonpower11_50 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_50 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 30 ∈ ([] : List ℕ) :=
    sieve_step 11 331 30 1 30 coeff11 seed11_50 [0] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  simp only [List.not_mem_nil] at h1

def seed11_51 : State ℤ := (2826119427367424, 19522283459550032201442083328, 134856138012741672619997848017467487480320)
theorem nonpower11_51 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_51 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 8 ∈ ([] : List ℕ) :=
    sieve_step 11 8192 8 1 8 coeff11 seed11_51 [0] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  simp only [List.not_mem_nil] at h1

def seed11_52 : State ℤ := (3577327420310016, 24711482179824886433642278400, 170702113727974820170964304833395323671040)
theorem nonpower11_52 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_52 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 8 ∈ ([] : List ℕ) :=
    sieve_step 11 8192 8 1 8 coeff11 seed11_52 [0] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  simp only [List.not_mem_nil] at h1

def seed11_53 : State ℤ := (8721772504835072, 60248308511629634731708471296, 416183599859779623716908157225127651673088)
theorem nonpower11_53 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_53 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 12 ∈ ([] : List ℕ) :=
    sieve_step 11 397 12 1 12 coeff11 seed11_53 [0] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  simp only [List.not_mem_nil] at h1

def seed11_54 : State ℤ := (11040098161992704, 76262851383884350828332580864, 526808947978842754642854161599392492194816)
theorem nonpower11_54 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_54 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 12 ∈ ([] : List ℕ) :=
    sieve_step 11 397 12 1 12 coeff11 seed11_54 [0] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  simp only [List.not_mem_nil] at h1

def seed11_55 : State ℤ := (26916525507447808, 185934124255163758427325608960, 1284396775294572018701690928491310791209984)
theorem nonpower11_55 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_55 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 8 ∈ ([] : List ℕ) :=
    sieve_step 11 8192 8 1 8 coeff11 seed11_55 [0] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  simp only [List.not_mem_nil] at h1

def seed11_56 : State ℤ := (34071180348067840, 235357088614813531294610165760, 1625801002750521659043619538158101438552064)
theorem nonpower11_56 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_56 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 30 ∈ ([7,17,27] : List ℕ) :=
    sieve_step 11 331 30 1 30 coeff11 seed11_56 [0] [7,17,27]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  have h2 : k % 120 ∈ ([] : List ℕ) :=
    sieve_step 11 89 40 30 4 coeff11 seed11_56 [7,17,27] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h1
  simp only [List.not_mem_nil] at h2

def seed11_57 : State ℤ := (83067902179501056, 573816915637745991378600936448, 3963815674002779187031018789848197214151680)
theorem nonpower11_57 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_57 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 4 ∈ ([] : List ℕ) :=
    sieve_step 11 8192 4 1 4 coeff11 seed11_57 [0] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  simp only [List.not_mem_nil] at h1

def seed11_58 : State ℤ := (105148098503486464, 726342618405514693035266098176, 5017433569960464696316727113046982198541312)
theorem nonpower11_58 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_58 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 4 ∈ ([] : List ℕ) :=
    sieve_step 11 8192 4 1 4 coeff11 seed11_58 [0] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  simp only [List.not_mem_nil] at h1

def seed11_59 : State ℤ := (256358361379123200, 1770873711272887747003087366144, 12232851249464287201434984979211382289797120)
theorem nonpower11_59 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_59 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 12 ∈ ([3,10] : List ℕ) :=
    sieve_step 11 397 12 1 12 coeff11 seed11_59 [0] [3,10]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  have h2 : k % 60 ∈ ([3,27] : List ℕ) :=
    sieve_step 11 331 30 12 5 coeff11 seed11_59 [3,10] [3,27]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h1
  have h3 : k % 720 ∈ ([] : List ℕ) :=
    sieve_step 11 199 720 60 12 coeff11 seed11_59 [3,27] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h2
  simp only [List.not_mem_nil] at h3

def seed11_60 : State ℤ := (324500722075258880, 2241587888502514809592307697664, 15484453254965330519522224055527585166901248)
theorem nonpower11_60 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_60 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 12 ∈ ([7,11] : List ℕ) :=
    sieve_step 11 397 12 1 12 coeff11 seed11_60 [0] [7,11]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  have h2 : k % 60 ∈ ([] : List ℕ) :=
    sieve_step 11 331 30 12 5 coeff11 seed11_60 [7,11] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h1
  simp only [List.not_mem_nil] at h2

def seed11_61 : State ℤ := (791155280461355008, 5465146836586431942665927260160, 37752171644350547113590663260832931853780992)
theorem nonpower11_61 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_61 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 12 ∈ ([1] : List ℕ) :=
    sieve_step 11 397 12 1 12 coeff11 seed11_61 [0] [1]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  have h2 : k % 60 ∈ ([13,49] : List ℕ) :=
    sieve_step 11 331 30 12 5 coeff11 seed11_61 [1] [13,49]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h1
  have h3 : k % 720 ∈ ([] : List ℕ) :=
    sieve_step 11 199 720 60 12 coeff11 seed11_61 [13,49] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h2
  simp only [List.not_mem_nil] at h3

def seed11_62 : State ℤ := (1001451477468327936, 6917832073397461328736459456512, 47787038784271476506224117486926896250863616)
theorem nonpower11_62 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_62 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 12 ∈ ([] : List ℕ) :=
    sieve_step 11 397 12 1 12 coeff11 seed11_62 [0] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  simp only [List.not_mem_nil] at h1

def seed11_63 : State ℤ := (2441608202080200704, 16866154686988922890587002112000, 116508116938552684658859228858814998438447104)
theorem nonpower11_63 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_63 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 12 ∈ ([] : List ℕ) :=
    sieve_step 11 397 12 1 12 coeff11 seed11_63 [0] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  simp only [List.not_mem_nil] at h1

def seed11_64 : State ℤ := (3090609646230718464, 21349330463993952509771617507328, 147477023448483345697903676969870168772249600)
theorem nonpower11_64 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_64 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 30 ∈ ([2,12,22] : List ℕ) :=
    sieve_step 11 331 30 1 30 coeff11 seed11_64 [0] [2,12,22]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  have h2 : k % 60 ∈ ([] : List ℕ) :=
    sieve_step 11 661 60 30 2 coeff11 seed11_64 [2,12,22] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h1
  simp only [List.not_mem_nil] at h2

def seed11_65 : State ℤ := (7535120803247575040, 52051149297777798057831538532352, 359559217955578983369211140802538959712423936)
theorem nonpower11_65 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_65 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 12 ∈ ([] : List ℕ) :=
    sieve_step 11 397 12 1 12 coeff11 seed11_65 [0] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  simp only [List.not_mem_nil] at h1

end A126326Powers
