import Projection
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing

theorem slope17_1 : BlockedSlope 17 1 :=
  ⟨⟨2,by decide⟩,by decide,by decide +kernel,by decide,
    ((CleanThree.of_pow (a:=1) (n:=2) (by decide)).mul ((CleanThree.of_pow (a:=1) (n:=2) (by decide)).mul ((CleanThree.of_pow (a:=1) (n:=2) (by decide)).mul ((CleanThree.of_pow (a:=1) (n:=2) (by decide)).mul (CleanThree.of_pow (a:=1) (n:=2) (by decide)))))),
    ((CleanThree.of_pow (a:=1) (n:=2) (by decide)).mul ((CleanThree.of_pow (a:=1) (n:=2) (by decide)).mul ((CleanThree.of_prime (n:=13) (by norm_num) (by decide)).mul (CleanThree.of_prime (n:=13) (by norm_num) (by decide)))))⟩

theorem slope41_1 : BlockedSlope 41 1 :=
  ⟨⟨2,by decide⟩,by decide,by decide +kernel,by decide,
    ((CleanThree.of_pow (a:=1) (n:=2) (by decide)).mul ((CleanThree.of_pow (a:=1) (n:=2) (by decide)).mul ((CleanThree.of_pow (a:=1) (n:=2) (by decide)).mul (CleanThree.of_prime (n:=7) (by norm_num) (by decide))))),
    ((CleanThree.of_pow (a:=1) (n:=2) (by decide)).mul ((CleanThree.of_pow (a:=1) (n:=2) (by decide)).mul (CleanThree.of_prime (n:=643) (by norm_num) (by decide))))⟩

theorem slope59_1 : BlockedSlope 59 1 :=
  ⟨⟨2,by decide⟩,by decide,by decide +kernel,by decide,
    ((CleanThree.of_pow (a:=1) (n:=2) (by decide)).mul (CleanThree.of_prime (n:=37) (by norm_num) (by decide))),
    ((CleanThree.of_pow (a:=1) (n:=2) (by decide)).mul ((CleanThree.of_pow (a:=1) (n:=5) (by decide)).mul ((CleanThree.of_pow (a:=1) (n:=5) (by decide)).mul ((CleanThree.of_pow (a:=1) (n:=5) (by decide)).mul (CleanThree.of_prime (n:=19) (by norm_num) (by decide))))))⟩

theorem slope119_1 : BlockedSlope 119 1 :=
  ⟨⟨2,by decide⟩,by decide,by decide +kernel,by decide,
    ((CleanThree.of_pow (a:=1) (n:=2) (by decide)).mul (CleanThree.of_prime (n:=67) (by norm_num) (by decide))),
    ((CleanThree.of_pow (a:=1) (n:=2) (by decide)).mul ((CleanThree.of_pow (a:=1) (n:=5) (by decide)).mul (CleanThree.of_prime (n:=1669) (by norm_num) (by decide))))⟩

theorem slope137_1 : BlockedSlope 137 1 :=
  ⟨⟨2,by decide⟩,by decide,by decide +kernel,by decide,
    ((CleanThree.of_pow (a:=1) (n:=2) (by decide)).mul ((CleanThree.of_pow (a:=1) (n:=2) (by decide)).mul ((CleanThree.of_pow (a:=1) (n:=2) (by decide)).mul (CleanThree.of_prime (n:=19) (by norm_num) (by decide))))),
    ((CleanThree.of_pow (a:=1) (n:=2) (by decide)).mul ((CleanThree.of_pow (a:=1) (n:=2) (by decide)).mul (CleanThree.of_prime (n:=5419) (by norm_num) (by decide))))⟩

theorem slope179_1 : BlockedSlope 179 1 :=
  ⟨⟨2,by decide⟩,by decide,by decide +kernel,by decide,
    ((CleanThree.of_pow (a:=1) (n:=2) (by decide)).mul (CleanThree.of_prime (n:=97) (by norm_num) (by decide))),
    ((CleanThree.of_pow (a:=1) (n:=2) (by decide)).mul ((CleanThree.of_pow (a:=1) (n:=5) (by decide)).mul (CleanThree.of_prime (n:=3583) (by norm_num) (by decide))))⟩

theorem slope209_1 : BlockedSlope 209 1 :=
  ⟨⟨2,by decide⟩,by decide,by decide +kernel,by decide,
    ((CleanThree.of_pow (a:=1) (n:=2) (by decide)).mul ((CleanThree.of_pow (a:=1) (n:=2) (by decide)).mul ((CleanThree.of_pow (a:=1) (n:=2) (by decide)).mul ((CleanThree.of_pow (a:=1) (n:=2) (by decide)).mul ((CleanThree.of_pow (a:=1) (n:=2) (by decide)).mul (CleanThree.of_prime (n:=7) (by norm_num) (by decide))))))),
    ((CleanThree.of_pow (a:=1) (n:=2) (by decide)).mul ((CleanThree.of_pow (a:=1) (n:=2) (by decide)).mul ((CleanThree.of_pow (a:=1) (n:=5) (by decide)).mul ((CleanThree.of_pow (a:=1) (n:=5) (by decide)).mul ((CleanThree.of_prime (n:=13) (by norm_num) (by decide)).mul (CleanThree.of_prime (n:=37) (by norm_num) (by decide)))))))⟩

theorem slope41_25 : BlockedSlope 41 25 :=
  ⟨⟨2,by decide⟩,by decide,by decide +kernel,by decide,
    ((CleanThree.of_pow (a:=1) (n:=2) (by decide)).mul ((CleanThree.of_pow (a:=1) (n:=2) (by decide)).mul ((CleanThree.of_pow (a:=1) (n:=2) (by decide)).mul ((CleanThree.of_pow (a:=1) (n:=2) (by decide)).mul ((CleanThree.of_pow (a:=1) (n:=2) (by decide)).mul (CleanThree.of_prime (n:=13) (by norm_num) (by decide))))))),
    ((CleanThree.of_pow (a:=1) (n:=2) (by decide)).mul ((CleanThree.of_pow (a:=1) (n:=2) (by decide)).mul (CleanThree.of_prime (n:=5743) (by norm_num) (by decide))))⟩

theorem slope161_25 : BlockedSlope 161 25 :=
  ⟨⟨2,by decide⟩,by decide,by decide +kernel,by decide,
    ((CleanThree.of_pow (a:=1) (n:=2) (by decide)).mul ((CleanThree.of_pow (a:=1) (n:=2) (by decide)).mul ((CleanThree.of_pow (a:=1) (n:=2) (by decide)).mul (CleanThree.of_prime (n:=67) (by norm_num) (by decide))))),
    ((CleanThree.of_pow (a:=1) (n:=2) (by decide)).mul ((CleanThree.of_pow (a:=1) (n:=2) (by decide)).mul (CleanThree.of_prime (n:=26833) (by norm_num) (by decide))))⟩

theorem slope233_25 : BlockedSlope 233 25 :=
  ⟨⟨2,by decide⟩,by decide,by decide +kernel,by decide,
    ((CleanThree.of_pow (a:=1) (n:=2) (by decide)).mul ((CleanThree.of_pow (a:=1) (n:=2) (by decide)).mul ((CleanThree.of_pow (a:=1) (n:=2) (by decide)).mul ((CleanThree.of_pow (a:=1) (n:=2) (by decide)).mul ((CleanThree.of_pow (a:=1) (n:=2) (by decide)).mul (CleanThree.of_prime (n:=19) (by norm_num) (by decide))))))),
    ((CleanThree.of_pow (a:=1) (n:=2) (by decide)).mul ((CleanThree.of_pow (a:=1) (n:=2) (by decide)).mul (CleanThree.of_prime (n:=42943) (by norm_num) (by decide))))⟩

theorem slope239_25 : BlockedSlope 239 25 :=
  ⟨⟨2,by decide⟩,by decide,by decide +kernel,by decide,
    ((CleanThree.of_pow (a:=1) (n:=2) (by decide)).mul (CleanThree.of_prime (n:=307) (by norm_num) (by decide))),
    ((CleanThree.of_pow (a:=1) (n:=2) (by decide)).mul ((CleanThree.of_pow (a:=1) (n:=5) (by decide)).mul (CleanThree.of_prime (n:=17761) (by norm_num) (by decide))))⟩

theorem slope257_25 : BlockedSlope 257 25 :=
  ⟨⟨2,by decide⟩,by decide,by decide +kernel,by decide,
    ((CleanThree.of_pow (a:=1) (n:=2) (by decide)).mul ((CleanThree.of_pow (a:=1) (n:=2) (by decide)).mul ((CleanThree.of_pow (a:=1) (n:=2) (by decide)).mul (CleanThree.of_prime (n:=79) (by norm_num) (by decide))))),
    ((CleanThree.of_pow (a:=1) (n:=2) (by decide)).mul ((CleanThree.of_pow (a:=1) (n:=2) (by decide)).mul (CleanThree.of_prime (n:=48889) (by norm_num) (by decide))))⟩

theorem slope353_25 : BlockedSlope 353 25 :=
  ⟨⟨2,by decide⟩,by decide,by decide +kernel,by decide,
    ((CleanThree.of_pow (a:=1) (n:=2) (by decide)).mul ((CleanThree.of_pow (a:=1) (n:=2) (by decide)).mul ((CleanThree.of_pow (a:=1) (n:=2) (by decide)).mul ((CleanThree.of_prime (n:=7) (by norm_num) (by decide)).mul (CleanThree.of_prime (n:=13) (by norm_num) (by decide)))))),
    ((CleanThree.of_pow (a:=1) (n:=2) (by decide)).mul ((CleanThree.of_pow (a:=1) (n:=2) (by decide)).mul (CleanThree.of_prime (n:=75553) (by norm_num) (by decide))))⟩

theorem slope359_25 : BlockedSlope 359 25 :=
  ⟨⟨2,by decide⟩,by decide,by decide +kernel,by decide,
    ((CleanThree.of_pow (a:=1) (n:=2) (by decide)).mul (CleanThree.of_prime (n:=367) (by norm_num) (by decide))),
    ((CleanThree.of_pow (a:=1) (n:=2) (by decide)).mul ((CleanThree.of_pow (a:=1) (n:=5) (by decide)).mul (CleanThree.of_prime (n:=30949) (by norm_num) (by decide))))⟩

theorem slope419_25 : BlockedSlope 419 25 :=
  ⟨⟨2,by decide⟩,by decide,by decide +kernel,by decide,
    ((CleanThree.of_pow (a:=1) (n:=2) (by decide)).mul (CleanThree.of_prime (n:=397) (by norm_num) (by decide))),
    ((CleanThree.of_pow (a:=1) (n:=2) (by decide)).mul ((CleanThree.of_pow (a:=1) (n:=5) (by decide)).mul ((CleanThree.of_prime (n:=13) (by norm_num) (by decide)).mul (CleanThree.of_prime (n:=2971) (by norm_num) (by decide)))))⟩

end ZeroSpacing
