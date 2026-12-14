
namespace ThreeSquareSpread
open OMA.S_oeis_a395008

def expectedRecords : List ℕ := [1, 4, 10, 16, 37, 58, 64, 130, 148, 232, 256, 445, 520, 592, 928, 1024, 1780, 2080, 2368, 3712, 4096, 7120, 8320, 9472, 14848, 16384, 28480, 33280, 37888, 59392]

theorem expected_small {n : ℕ} (hn : n≤445) :
    n∈expectedRecords ↔ n∈(#[1,4,10,16,37,58,64,130,148,232,256,445]:Array ℕ) := by
  simp [expectedRecords]
  omega

theorem expected_large {n : ℕ} (hn : 445<n) (hu : n≤65535) :
    n∈expectedRecords ↔ ∃ m, m∈expectedRecords ∧ 112 ≤ m ∧ n=4*m := by
  simp only [expectedRecords,List.mem_cons,List.not_mem_nil,or_false]
  simp only [or_and_right,exists_or,exists_eq_left]
  norm_num
  omega

theorem record_set_to_65535 {n : ℕ} (hu : n≤65535) :
    n∈recordsThrough n ↔ n∈expectedRecords := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hs : n≤445
    · exact (initial_record_set n hs).trans (expected_small hs).symm
    · change Record n ↔ _
      rw [record_scaling_below (by omega) hu,expected_large (by omega) hu]
      constructor
      · rintro ⟨m,hm,hr,he⟩
        exact ⟨m,(ih m (by omega) (by omega)).mp hr,hm,he⟩
      · rintro ⟨m,hr,hm,he⟩
        exact ⟨m,hm,(ih m (by omega) (by omega)).mpr hr,he⟩



theorem bounded_record_count {k : ℕ} (hk : k≤65536) :
    Nat.count (fun j => j∈recordsThrough j) k =
    (expectedRecords.toFinset.filter (fun j => j<k)).card := by
  rw [Nat.count_eq_card_filter_range]
  congr 1
  ext j
  simp only [Finset.mem_filter,Finset.mem_range,List.mem_toFinset]
  constructor
  · rintro ⟨hjk,hj⟩
    exact ⟨(record_set_to_65535 (by omega)).mp hj,hjk⟩
  · rintro ⟨hj,hjk⟩
    exact ⟨hjk,(record_set_to_65535 (by omega)).mpr hj⟩

theorem bounded_entry {i k : ℕ} (hk : k≤65535) (hm : k∈expectedRecords)
    (hc : (expectedRecords.toFinset.filter (fun j => j<k)).card=i) : a (i+1)=k := by
  have ht := Nat.nth_count (p:=fun j => j∈recordsThrough j) ((record_set_to_65535 hk).mpr hm)
  rw [bounded_record_count (by omega),hc] at ht
  simpa only [a,Nat.add_sub_cancel] using ht

theorem entry1 : a 1=1 := by
  apply bounded_entry (i:=0) <;> decide +kernel

theorem entry2 : a 2=4 := by
  apply bounded_entry (i:=1) <;> decide +kernel

theorem entry3 : a 3=10 := by
  apply bounded_entry (i:=2) <;> decide +kernel

theorem entry4 : a 4=16 := by
  apply bounded_entry (i:=3) <;> decide +kernel

theorem entry5 : a 5=37 := by
  apply bounded_entry (i:=4) <;> decide +kernel

theorem entry6 : a 6=58 := by
  apply bounded_entry (i:=5) <;> decide +kernel

theorem entry7 : a 7=64 := by
  apply bounded_entry (i:=6) <;> decide +kernel

theorem entry8 : a 8=130 := by
  apply bounded_entry (i:=7) <;> decide +kernel

theorem entry9 : a 9=148 := by
  apply bounded_entry (i:=8) <;> decide +kernel

theorem entry10 : a 10=232 := by
  apply bounded_entry (i:=9) <;> decide +kernel

theorem entry11 : a 11=256 := by
  apply bounded_entry (i:=10) <;> decide +kernel

theorem entry12 : a 12=445 := by
  apply bounded_entry (i:=11) <;> decide +kernel

theorem entry13 : a 13=520 := by
  apply bounded_entry (i:=12) <;> decide +kernel

theorem entry14 : a 14=592 := by
  apply bounded_entry (i:=13) <;> decide +kernel

theorem entry15 : a 15=928 := by
  apply bounded_entry (i:=14) <;> decide +kernel

theorem entry16 : a 16=1024 := by
  apply bounded_entry (i:=15) <;> decide +kernel

theorem entry17 : a 17=1780 := by
  apply bounded_entry (i:=16) <;> decide +kernel

theorem entry18 : a 18=2080 := by
  apply bounded_entry (i:=17) <;> decide +kernel

theorem entry19 : a 19=2368 := by
  apply bounded_entry (i:=18) <;> decide +kernel

theorem entry20 : a 20=3712 := by
  apply bounded_entry (i:=19) <;> decide +kernel

theorem entry21 : a 21=4096 := by
  apply bounded_entry (i:=20) <;> decide +kernel

theorem entry22 : a 22=7120 := by
  apply bounded_entry (i:=21) <;> decide +kernel

theorem entry23 : a 23=8320 := by
  apply bounded_entry (i:=22) <;> decide +kernel

theorem entry24 : a 24=9472 := by
  apply bounded_entry (i:=23) <;> decide +kernel

theorem entry25 : a 25=14848 := by
  apply bounded_entry (i:=24) <;> decide +kernel

theorem entry26 : a 26=16384 := by
  apply bounded_entry (i:=25) <;> decide +kernel

theorem entry27 : a 27=28480 := by
  apply bounded_entry (i:=26) <;> decide +kernel

theorem entry28 : a 28=33280 := by
  apply bounded_entry (i:=27) <;> decide +kernel

theorem entry29 : a 29=37888 := by
  apply bounded_entry (i:=28) <;> decide +kernel

theorem entry30 : a 30=59392 := by
  apply bounded_entry (i:=29) <;> decide +kernel

theorem entry31 : a 31=65536 := by
  have hr : 65536∈recordsThrough 65536 := by simpa using power_four_record 8
  have ht := Nat.nth_count (p:=fun j => j∈recordsThrough j) hr
  rw [bounded_record_count (by omega)] at ht
  have hc : (expectedRecords.toFinset.filter (fun j => j<65536)).card=30 := by decide +kernel
  rw [hc] at ht
  exact ht

theorem recurrence_through31 (n : ℕ) (hn : 13≤n) (hu : n≤31) : a n=4*a (n-5) := by
  interval_cases n <;> norm_num [entry1,entry2,entry3,entry4,entry5,entry6,entry7,entry8,entry9,entry10,entry11,entry12,entry13,entry14,entry15,entry16,entry17,entry18,entry19,entry20,entry21,entry22,entry23,entry24,entry25,entry26,entry27,entry28,entry29,entry30,entry31]

end ThreeSquareSpread
