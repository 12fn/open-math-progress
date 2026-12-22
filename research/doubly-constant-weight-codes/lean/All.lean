import Row23
import Row27
import Row31
import Row35
import Row39
import Row45
import Row47
import Row53
import Row55
import Row57
import Row59
import Row61
import Row63
import Row65
import Row67
import Row165
import Row175
import Row191

open DCW
namespace Result

-- Exactly the next k odd second lengths starting at s
def Band (v s k : ℕ) := ∀ i : ℕ, i < k → Optimal v (s+2*i)

theorem stop (v s : ℕ) : Band v s 0 := by
  intro i hi
  omega

theorem step {v s k : ℕ} (h : Optimal v s) (t : Band v (s+2) k) : Band v s (k+1) := by
  intro i hi
  cases i with
  | zero => simpa using h
  | succ i =>
    rw [show s+2*(i+1)=s+2+2*i by omega]
    exact t i (by omega)

set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem band23 : Band 23 23 12 := by
  refine step (k:=11) Row23.opt23_23 ?_
  refine step (k:=10) Row23.opt23_25 ?_
  refine step (k:=9) Row23.opt23_27 ?_
  refine step (k:=8) Row23.opt23_29 ?_
  refine step (k:=7) Row23.opt23_31 ?_
  refine step (k:=6) Row23.opt23_33 ?_
  refine step (k:=5) Row23.opt23_35 ?_
  refine step (k:=4) Row23.opt23_37 ?_
  refine step (k:=3) Row23.opt23_39 ?_
  refine step (k:=2) Row23.opt23_41 ?_
  refine step (k:=1) Row23.opt23_43 ?_
  refine step (k:=0) Row23.opt23_45 ?_
  exact stop _ _
theorem band27 : Band 27 27 14 := by
  refine step (k:=13) Row27.opt27_27 ?_
  refine step (k:=12) Row27.opt27_29 ?_
  refine step (k:=11) Row27.opt27_31 ?_
  refine step (k:=10) Row27.opt27_33 ?_
  refine step (k:=9) Row27.opt27_35 ?_
  refine step (k:=8) Row27.opt27_37 ?_
  refine step (k:=7) Row27.opt27_39 ?_
  refine step (k:=6) Row27.opt27_41 ?_
  refine step (k:=5) Row27.opt27_43 ?_
  refine step (k:=4) Row27.opt27_45 ?_
  refine step (k:=3) Row27.opt27_47 ?_
  refine step (k:=2) Row27.opt27_49 ?_
  refine step (k:=1) Row27.opt27_51 ?_
  refine step (k:=0) Row27.opt27_53 ?_
  exact stop _ _
theorem band31 : Band 31 31 16 := by
  refine step (k:=15) Row31.opt31_31 ?_
  refine step (k:=14) Row31.opt31_33 ?_
  refine step (k:=13) Row31.opt31_35 ?_
  refine step (k:=12) Row31.opt31_37 ?_
  refine step (k:=11) Row31.opt31_39 ?_
  refine step (k:=10) Row31.opt31_41 ?_
  refine step (k:=9) Row31.opt31_43 ?_
  refine step (k:=8) Row31.opt31_45 ?_
  refine step (k:=7) Row31.opt31_47 ?_
  refine step (k:=6) Row31.opt31_49 ?_
  refine step (k:=5) Row31.opt31_51 ?_
  refine step (k:=4) Row31.opt31_53 ?_
  refine step (k:=3) Row31.opt31_55 ?_
  refine step (k:=2) Row31.opt31_57 ?_
  refine step (k:=1) Row31.opt31_59 ?_
  refine step (k:=0) Row31.opt31_61 ?_
  exact stop _ _
theorem band35 : Band 35 35 18 := by
  refine step (k:=17) Row35.opt35_35 ?_
  refine step (k:=16) Row35.opt35_37 ?_
  refine step (k:=15) Row35.opt35_39 ?_
  refine step (k:=14) Row35.opt35_41 ?_
  refine step (k:=13) Row35.opt35_43 ?_
  refine step (k:=12) Row35.opt35_45 ?_
  refine step (k:=11) Row35.opt35_47 ?_
  refine step (k:=10) Row35.opt35_49 ?_
  refine step (k:=9) Row35.opt35_51 ?_
  refine step (k:=8) Row35.opt35_53 ?_
  refine step (k:=7) Row35.opt35_55 ?_
  refine step (k:=6) Row35.opt35_57 ?_
  refine step (k:=5) Row35.opt35_59 ?_
  refine step (k:=4) Row35.opt35_61 ?_
  refine step (k:=3) Row35.opt35_63 ?_
  refine step (k:=2) Row35.opt35_65 ?_
  refine step (k:=1) Row35.opt35_67 ?_
  refine step (k:=0) Row35.opt35_69 ?_
  exact stop _ _
theorem band39 : Band 39 39 20 := by
  refine step (k:=19) Row39.opt39_39 ?_
  refine step (k:=18) Row39.opt39_41 ?_
  refine step (k:=17) Row39.opt39_43 ?_
  refine step (k:=16) Row39.opt39_45 ?_
  refine step (k:=15) Row39.opt39_47 ?_
  refine step (k:=14) Row39.opt39_49 ?_
  refine step (k:=13) Row39.opt39_51 ?_
  refine step (k:=12) Row39.opt39_53 ?_
  refine step (k:=11) Row39.opt39_55 ?_
  refine step (k:=10) Row39.opt39_57 ?_
  refine step (k:=9) Row39.opt39_59 ?_
  refine step (k:=8) Row39.opt39_61 ?_
  refine step (k:=7) Row39.opt39_63 ?_
  refine step (k:=6) Row39.opt39_65 ?_
  refine step (k:=5) Row39.opt39_67 ?_
  refine step (k:=4) Row39.opt39_69 ?_
  refine step (k:=3) Row39.opt39_71 ?_
  refine step (k:=2) Row39.opt39_73 ?_
  refine step (k:=1) Row39.opt39_75 ?_
  refine step (k:=0) Row39.opt39_77 ?_
  exact stop _ _
theorem band45 : Band 45 45 23 := by
  refine step (k:=22) Row45.opt45_45 ?_
  refine step (k:=21) Row45.opt45_47 ?_
  refine step (k:=20) Row45.opt45_49 ?_
  refine step (k:=19) Row45.opt45_51 ?_
  refine step (k:=18) Row45.opt45_53 ?_
  refine step (k:=17) Row45.opt45_55 ?_
  refine step (k:=16) Row45.opt45_57 ?_
  refine step (k:=15) Row45.opt45_59 ?_
  refine step (k:=14) Row45.opt45_61 ?_
  refine step (k:=13) Row45.opt45_63 ?_
  refine step (k:=12) Row45.opt45_65 ?_
  refine step (k:=11) Row45.opt45_67 ?_
  refine step (k:=10) Row45.opt45_69 ?_
  refine step (k:=9) Row45.opt45_71 ?_
  refine step (k:=8) Row45.opt45_73 ?_
  refine step (k:=7) Row45.opt45_75 ?_
  refine step (k:=6) Row45.opt45_77 ?_
  refine step (k:=5) Row45.opt45_79 ?_
  refine step (k:=4) Row45.opt45_81 ?_
  refine step (k:=3) Row45.opt45_83 ?_
  refine step (k:=2) Row45.opt45_85 ?_
  refine step (k:=1) Row45.opt45_87 ?_
  refine step (k:=0) Row45.opt45_89 ?_
  exact stop _ _
theorem band47 : Band 47 47 24 := by
  refine step (k:=23) Row47.opt47_47 ?_
  refine step (k:=22) Row47.opt47_49 ?_
  refine step (k:=21) Row47.opt47_51 ?_
  refine step (k:=20) Row47.opt47_53 ?_
  refine step (k:=19) Row47.opt47_55 ?_
  refine step (k:=18) Row47.opt47_57 ?_
  refine step (k:=17) Row47.opt47_59 ?_
  refine step (k:=16) Row47.opt47_61 ?_
  refine step (k:=15) Row47.opt47_63 ?_
  refine step (k:=14) Row47.opt47_65 ?_
  refine step (k:=13) Row47.opt47_67 ?_
  refine step (k:=12) Row47.opt47_69 ?_
  refine step (k:=11) Row47.opt47_71 ?_
  refine step (k:=10) Row47.opt47_73 ?_
  refine step (k:=9) Row47.opt47_75 ?_
  refine step (k:=8) Row47.opt47_77 ?_
  refine step (k:=7) Row47.opt47_79 ?_
  refine step (k:=6) Row47.opt47_81 ?_
  refine step (k:=5) Row47.opt47_83 ?_
  refine step (k:=4) Row47.opt47_85 ?_
  refine step (k:=3) Row47.opt47_87 ?_
  refine step (k:=2) Row47.opt47_89 ?_
  refine step (k:=1) Row47.opt47_91 ?_
  refine step (k:=0) Row47.opt47_93 ?_
  exact stop _ _
theorem band53 : Band 53 53 27 := by
  refine step (k:=26) Row53.opt53_53 ?_
  refine step (k:=25) Row53.opt53_55 ?_
  refine step (k:=24) Row53.opt53_57 ?_
  refine step (k:=23) Row53.opt53_59 ?_
  refine step (k:=22) Row53.opt53_61 ?_
  refine step (k:=21) Row53.opt53_63 ?_
  refine step (k:=20) Row53.opt53_65 ?_
  refine step (k:=19) Row53.opt53_67 ?_
  refine step (k:=18) Row53.opt53_69 ?_
  refine step (k:=17) Row53.opt53_71 ?_
  refine step (k:=16) Row53.opt53_73 ?_
  refine step (k:=15) Row53.opt53_75 ?_
  refine step (k:=14) Row53.opt53_77 ?_
  refine step (k:=13) Row53.opt53_79 ?_
  refine step (k:=12) Row53.opt53_81 ?_
  refine step (k:=11) Row53.opt53_83 ?_
  refine step (k:=10) Row53.opt53_85 ?_
  refine step (k:=9) Row53.opt53_87 ?_
  refine step (k:=8) Row53.opt53_89 ?_
  refine step (k:=7) Row53.opt53_91 ?_
  refine step (k:=6) Row53.opt53_93 ?_
  refine step (k:=5) Row53.opt53_95 ?_
  refine step (k:=4) Row53.opt53_97 ?_
  refine step (k:=3) Row53.opt53_99 ?_
  refine step (k:=2) Row53.opt53_101 ?_
  refine step (k:=1) Row53.opt53_103 ?_
  refine step (k:=0) Row53.opt53_105 ?_
  exact stop _ _
theorem band55 : Band 55 55 28 := by
  refine step (k:=27) Row55.opt55_55 ?_
  refine step (k:=26) Row55.opt55_57 ?_
  refine step (k:=25) Row55.opt55_59 ?_
  refine step (k:=24) Row55.opt55_61 ?_
  refine step (k:=23) Row55.opt55_63 ?_
  refine step (k:=22) Row55.opt55_65 ?_
  refine step (k:=21) Row55.opt55_67 ?_
  refine step (k:=20) Row55.opt55_69 ?_
  refine step (k:=19) Row55.opt55_71 ?_
  refine step (k:=18) Row55.opt55_73 ?_
  refine step (k:=17) Row55.opt55_75 ?_
  refine step (k:=16) Row55.opt55_77 ?_
  refine step (k:=15) Row55.opt55_79 ?_
  refine step (k:=14) Row55.opt55_81 ?_
  refine step (k:=13) Row55.opt55_83 ?_
  refine step (k:=12) Row55.opt55_85 ?_
  refine step (k:=11) Row55.opt55_87 ?_
  refine step (k:=10) Row55.opt55_89 ?_
  refine step (k:=9) Row55.opt55_91 ?_
  refine step (k:=8) Row55.opt55_93 ?_
  refine step (k:=7) Row55.opt55_95 ?_
  refine step (k:=6) Row55.opt55_97 ?_
  refine step (k:=5) Row55.opt55_99 ?_
  refine step (k:=4) Row55.opt55_101 ?_
  refine step (k:=3) Row55.opt55_103 ?_
  refine step (k:=2) Row55.opt55_105 ?_
  refine step (k:=1) Row55.opt55_107 ?_
  refine step (k:=0) Row55.opt55_109 ?_
  exact stop _ _
theorem band57 : Band 57 57 29 := by
  refine step (k:=28) Row57.opt57_57 ?_
  refine step (k:=27) Row57.opt57_59 ?_
  refine step (k:=26) Row57.opt57_61 ?_
  refine step (k:=25) Row57.opt57_63 ?_
  refine step (k:=24) Row57.opt57_65 ?_
  refine step (k:=23) Row57.opt57_67 ?_
  refine step (k:=22) Row57.opt57_69 ?_
  refine step (k:=21) Row57.opt57_71 ?_
  refine step (k:=20) Row57.opt57_73 ?_
  refine step (k:=19) Row57.opt57_75 ?_
  refine step (k:=18) Row57.opt57_77 ?_
  refine step (k:=17) Row57.opt57_79 ?_
  refine step (k:=16) Row57.opt57_81 ?_
  refine step (k:=15) Row57.opt57_83 ?_
  refine step (k:=14) Row57.opt57_85 ?_
  refine step (k:=13) Row57.opt57_87 ?_
  refine step (k:=12) Row57.opt57_89 ?_
  refine step (k:=11) Row57.opt57_91 ?_
  refine step (k:=10) Row57.opt57_93 ?_
  refine step (k:=9) Row57.opt57_95 ?_
  refine step (k:=8) Row57.opt57_97 ?_
  refine step (k:=7) Row57.opt57_99 ?_
  refine step (k:=6) Row57.opt57_101 ?_
  refine step (k:=5) Row57.opt57_103 ?_
  refine step (k:=4) Row57.opt57_105 ?_
  refine step (k:=3) Row57.opt57_107 ?_
  refine step (k:=2) Row57.opt57_109 ?_
  refine step (k:=1) Row57.opt57_111 ?_
  refine step (k:=0) Row57.opt57_113 ?_
  exact stop _ _
theorem band59 : Band 59 59 30 := by
  refine step (k:=29) Row59.opt59_59 ?_
  refine step (k:=28) Row59.opt59_61 ?_
  refine step (k:=27) Row59.opt59_63 ?_
  refine step (k:=26) Row59.opt59_65 ?_
  refine step (k:=25) Row59.opt59_67 ?_
  refine step (k:=24) Row59.opt59_69 ?_
  refine step (k:=23) Row59.opt59_71 ?_
  refine step (k:=22) Row59.opt59_73 ?_
  refine step (k:=21) Row59.opt59_75 ?_
  refine step (k:=20) Row59.opt59_77 ?_
  refine step (k:=19) Row59.opt59_79 ?_
  refine step (k:=18) Row59.opt59_81 ?_
  refine step (k:=17) Row59.opt59_83 ?_
  refine step (k:=16) Row59.opt59_85 ?_
  refine step (k:=15) Row59.opt59_87 ?_
  refine step (k:=14) Row59.opt59_89 ?_
  refine step (k:=13) Row59.opt59_91 ?_
  refine step (k:=12) Row59.opt59_93 ?_
  refine step (k:=11) Row59.opt59_95 ?_
  refine step (k:=10) Row59.opt59_97 ?_
  refine step (k:=9) Row59.opt59_99 ?_
  refine step (k:=8) Row59.opt59_101 ?_
  refine step (k:=7) Row59.opt59_103 ?_
  refine step (k:=6) Row59.opt59_105 ?_
  refine step (k:=5) Row59.opt59_107 ?_
  refine step (k:=4) Row59.opt59_109 ?_
  refine step (k:=3) Row59.opt59_111 ?_
  refine step (k:=2) Row59.opt59_113 ?_
  refine step (k:=1) Row59.opt59_115 ?_
  refine step (k:=0) Row59.opt59_117 ?_
  exact stop _ _
theorem band61 : Band 61 61 31 := by
  refine step (k:=30) Row61.opt61_61 ?_
  refine step (k:=29) Row61.opt61_63 ?_
  refine step (k:=28) Row61.opt61_65 ?_
  refine step (k:=27) Row61.opt61_67 ?_
  refine step (k:=26) Row61.opt61_69 ?_
  refine step (k:=25) Row61.opt61_71 ?_
  refine step (k:=24) Row61.opt61_73 ?_
  refine step (k:=23) Row61.opt61_75 ?_
  refine step (k:=22) Row61.opt61_77 ?_
  refine step (k:=21) Row61.opt61_79 ?_
  refine step (k:=20) Row61.opt61_81 ?_
  refine step (k:=19) Row61.opt61_83 ?_
  refine step (k:=18) Row61.opt61_85 ?_
  refine step (k:=17) Row61.opt61_87 ?_
  refine step (k:=16) Row61.opt61_89 ?_
  refine step (k:=15) Row61.opt61_91 ?_
  refine step (k:=14) Row61.opt61_93 ?_
  refine step (k:=13) Row61.opt61_95 ?_
  refine step (k:=12) Row61.opt61_97 ?_
  refine step (k:=11) Row61.opt61_99 ?_
  refine step (k:=10) Row61.opt61_101 ?_
  refine step (k:=9) Row61.opt61_103 ?_
  refine step (k:=8) Row61.opt61_105 ?_
  refine step (k:=7) Row61.opt61_107 ?_
  refine step (k:=6) Row61.opt61_109 ?_
  refine step (k:=5) Row61.opt61_111 ?_
  refine step (k:=4) Row61.opt61_113 ?_
  refine step (k:=3) Row61.opt61_115 ?_
  refine step (k:=2) Row61.opt61_117 ?_
  refine step (k:=1) Row61.opt61_119 ?_
  refine step (k:=0) Row61.opt61_121 ?_
  exact stop _ _
theorem band63 : Band 63 63 32 := by
  refine step (k:=31) Row63.opt63_63 ?_
  refine step (k:=30) Row63.opt63_65 ?_
  refine step (k:=29) Row63.opt63_67 ?_
  refine step (k:=28) Row63.opt63_69 ?_
  refine step (k:=27) Row63.opt63_71 ?_
  refine step (k:=26) Row63.opt63_73 ?_
  refine step (k:=25) Row63.opt63_75 ?_
  refine step (k:=24) Row63.opt63_77 ?_
  refine step (k:=23) Row63.opt63_79 ?_
  refine step (k:=22) Row63.opt63_81 ?_
  refine step (k:=21) Row63.opt63_83 ?_
  refine step (k:=20) Row63.opt63_85 ?_
  refine step (k:=19) Row63.opt63_87 ?_
  refine step (k:=18) Row63.opt63_89 ?_
  refine step (k:=17) Row63.opt63_91 ?_
  refine step (k:=16) Row63.opt63_93 ?_
  refine step (k:=15) Row63.opt63_95 ?_
  refine step (k:=14) Row63.opt63_97 ?_
  refine step (k:=13) Row63.opt63_99 ?_
  refine step (k:=12) Row63.opt63_101 ?_
  refine step (k:=11) Row63.opt63_103 ?_
  refine step (k:=10) Row63.opt63_105 ?_
  refine step (k:=9) Row63.opt63_107 ?_
  refine step (k:=8) Row63.opt63_109 ?_
  refine step (k:=7) Row63.opt63_111 ?_
  refine step (k:=6) Row63.opt63_113 ?_
  refine step (k:=5) Row63.opt63_115 ?_
  refine step (k:=4) Row63.opt63_117 ?_
  refine step (k:=3) Row63.opt63_119 ?_
  refine step (k:=2) Row63.opt63_121 ?_
  refine step (k:=1) Row63.opt63_123 ?_
  refine step (k:=0) Row63.opt63_125 ?_
  exact stop _ _
theorem band65 : Band 65 65 33 := by
  refine step (k:=32) Row65.opt65_65 ?_
  refine step (k:=31) Row65.opt65_67 ?_
  refine step (k:=30) Row65.opt65_69 ?_
  refine step (k:=29) Row65.opt65_71 ?_
  refine step (k:=28) Row65.opt65_73 ?_
  refine step (k:=27) Row65.opt65_75 ?_
  refine step (k:=26) Row65.opt65_77 ?_
  refine step (k:=25) Row65.opt65_79 ?_
  refine step (k:=24) Row65.opt65_81 ?_
  refine step (k:=23) Row65.opt65_83 ?_
  refine step (k:=22) Row65.opt65_85 ?_
  refine step (k:=21) Row65.opt65_87 ?_
  refine step (k:=20) Row65.opt65_89 ?_
  refine step (k:=19) Row65.opt65_91 ?_
  refine step (k:=18) Row65.opt65_93 ?_
  refine step (k:=17) Row65.opt65_95 ?_
  refine step (k:=16) Row65.opt65_97 ?_
  refine step (k:=15) Row65.opt65_99 ?_
  refine step (k:=14) Row65.opt65_101 ?_
  refine step (k:=13) Row65.opt65_103 ?_
  refine step (k:=12) Row65.opt65_105 ?_
  refine step (k:=11) Row65.opt65_107 ?_
  refine step (k:=10) Row65.opt65_109 ?_
  refine step (k:=9) Row65.opt65_111 ?_
  refine step (k:=8) Row65.opt65_113 ?_
  refine step (k:=7) Row65.opt65_115 ?_
  refine step (k:=6) Row65.opt65_117 ?_
  refine step (k:=5) Row65.opt65_119 ?_
  refine step (k:=4) Row65.opt65_121 ?_
  refine step (k:=3) Row65.opt65_123 ?_
  refine step (k:=2) Row65.opt65_125 ?_
  refine step (k:=1) Row65.opt65_127 ?_
  refine step (k:=0) Row65.opt65_129 ?_
  exact stop _ _
theorem band67 : Band 67 67 34 := by
  refine step (k:=33) Row67.opt67_67 ?_
  refine step (k:=32) Row67.opt67_69 ?_
  refine step (k:=31) Row67.opt67_71 ?_
  refine step (k:=30) Row67.opt67_73 ?_
  refine step (k:=29) Row67.opt67_75 ?_
  refine step (k:=28) Row67.opt67_77 ?_
  refine step (k:=27) Row67.opt67_79 ?_
  refine step (k:=26) Row67.opt67_81 ?_
  refine step (k:=25) Row67.opt67_83 ?_
  refine step (k:=24) Row67.opt67_85 ?_
  refine step (k:=23) Row67.opt67_87 ?_
  refine step (k:=22) Row67.opt67_89 ?_
  refine step (k:=21) Row67.opt67_91 ?_
  refine step (k:=20) Row67.opt67_93 ?_
  refine step (k:=19) Row67.opt67_95 ?_
  refine step (k:=18) Row67.opt67_97 ?_
  refine step (k:=17) Row67.opt67_99 ?_
  refine step (k:=16) Row67.opt67_101 ?_
  refine step (k:=15) Row67.opt67_103 ?_
  refine step (k:=14) Row67.opt67_105 ?_
  refine step (k:=13) Row67.opt67_107 ?_
  refine step (k:=12) Row67.opt67_109 ?_
  refine step (k:=11) Row67.opt67_111 ?_
  refine step (k:=10) Row67.opt67_113 ?_
  refine step (k:=9) Row67.opt67_115 ?_
  refine step (k:=8) Row67.opt67_117 ?_
  refine step (k:=7) Row67.opt67_119 ?_
  refine step (k:=6) Row67.opt67_121 ?_
  refine step (k:=5) Row67.opt67_123 ?_
  refine step (k:=4) Row67.opt67_125 ?_
  refine step (k:=3) Row67.opt67_127 ?_
  refine step (k:=2) Row67.opt67_129 ?_
  refine step (k:=1) Row67.opt67_131 ?_
  refine step (k:=0) Row67.opt67_133 ?_
  exact stop _ _
theorem band165 : Band 165 165 83 := by
  refine step (k:=82) Row165.opt165_165 ?_
  refine step (k:=81) Row165.opt165_167 ?_
  refine step (k:=80) Row165.opt165_169 ?_
  refine step (k:=79) Row165.opt165_171 ?_
  refine step (k:=78) Row165.opt165_173 ?_
  refine step (k:=77) Row165.opt165_175 ?_
  refine step (k:=76) Row165.opt165_177 ?_
  refine step (k:=75) Row165.opt165_179 ?_
  refine step (k:=74) Row165.opt165_181 ?_
  refine step (k:=73) Row165.opt165_183 ?_
  refine step (k:=72) Row165.opt165_185 ?_
  refine step (k:=71) Row165.opt165_187 ?_
  refine step (k:=70) Row165.opt165_189 ?_
  refine step (k:=69) Row165.opt165_191 ?_
  refine step (k:=68) Row165.opt165_193 ?_
  refine step (k:=67) Row165.opt165_195 ?_
  refine step (k:=66) Row165.opt165_197 ?_
  refine step (k:=65) Row165.opt165_199 ?_
  refine step (k:=64) Row165.opt165_201 ?_
  refine step (k:=63) Row165.opt165_203 ?_
  refine step (k:=62) Row165.opt165_205 ?_
  refine step (k:=61) Row165.opt165_207 ?_
  refine step (k:=60) Row165.opt165_209 ?_
  refine step (k:=59) Row165.opt165_211 ?_
  refine step (k:=58) Row165.opt165_213 ?_
  refine step (k:=57) Row165.opt165_215 ?_
  refine step (k:=56) Row165.opt165_217 ?_
  refine step (k:=55) Row165.opt165_219 ?_
  refine step (k:=54) Row165.opt165_221 ?_
  refine step (k:=53) Row165.opt165_223 ?_
  refine step (k:=52) Row165.opt165_225 ?_
  refine step (k:=51) Row165.opt165_227 ?_
  refine step (k:=50) Row165.opt165_229 ?_
  refine step (k:=49) Row165.opt165_231 ?_
  refine step (k:=48) Row165.opt165_233 ?_
  refine step (k:=47) Row165.opt165_235 ?_
  refine step (k:=46) Row165.opt165_237 ?_
  refine step (k:=45) Row165.opt165_239 ?_
  refine step (k:=44) Row165.opt165_241 ?_
  refine step (k:=43) Row165.opt165_243 ?_
  refine step (k:=42) Row165.opt165_245 ?_
  refine step (k:=41) Row165.opt165_247 ?_
  refine step (k:=40) Row165.opt165_249 ?_
  refine step (k:=39) Row165.opt165_251 ?_
  refine step (k:=38) Row165.opt165_253 ?_
  refine step (k:=37) Row165.opt165_255 ?_
  refine step (k:=36) Row165.opt165_257 ?_
  refine step (k:=35) Row165.opt165_259 ?_
  refine step (k:=34) Row165.opt165_261 ?_
  refine step (k:=33) Row165.opt165_263 ?_
  refine step (k:=32) Row165.opt165_265 ?_
  refine step (k:=31) Row165.opt165_267 ?_
  refine step (k:=30) Row165.opt165_269 ?_
  refine step (k:=29) Row165.opt165_271 ?_
  refine step (k:=28) Row165.opt165_273 ?_
  refine step (k:=27) Row165.opt165_275 ?_
  refine step (k:=26) Row165.opt165_277 ?_
  refine step (k:=25) Row165.opt165_279 ?_
  refine step (k:=24) Row165.opt165_281 ?_
  refine step (k:=23) Row165.opt165_283 ?_
  refine step (k:=22) Row165.opt165_285 ?_
  refine step (k:=21) Row165.opt165_287 ?_
  refine step (k:=20) Row165.opt165_289 ?_
  refine step (k:=19) Row165.opt165_291 ?_
  refine step (k:=18) Row165.opt165_293 ?_
  refine step (k:=17) Row165.opt165_295 ?_
  refine step (k:=16) Row165.opt165_297 ?_
  refine step (k:=15) Row165.opt165_299 ?_
  refine step (k:=14) Row165.opt165_301 ?_
  refine step (k:=13) Row165.opt165_303 ?_
  refine step (k:=12) Row165.opt165_305 ?_
  refine step (k:=11) Row165.opt165_307 ?_
  refine step (k:=10) Row165.opt165_309 ?_
  refine step (k:=9) Row165.opt165_311 ?_
  refine step (k:=8) Row165.opt165_313 ?_
  refine step (k:=7) Row165.opt165_315 ?_
  refine step (k:=6) Row165.opt165_317 ?_
  refine step (k:=5) Row165.opt165_319 ?_
  refine step (k:=4) Row165.opt165_321 ?_
  refine step (k:=3) Row165.opt165_323 ?_
  refine step (k:=2) Row165.opt165_325 ?_
  refine step (k:=1) Row165.opt165_327 ?_
  refine step (k:=0) Row165.opt165_329 ?_
  exact stop _ _
theorem band175 : Band 175 175 88 := by
  refine step (k:=87) Row175.opt175_175 ?_
  refine step (k:=86) Row175.opt175_177 ?_
  refine step (k:=85) Row175.opt175_179 ?_
  refine step (k:=84) Row175.opt175_181 ?_
  refine step (k:=83) Row175.opt175_183 ?_
  refine step (k:=82) Row175.opt175_185 ?_
  refine step (k:=81) Row175.opt175_187 ?_
  refine step (k:=80) Row175.opt175_189 ?_
  refine step (k:=79) Row175.opt175_191 ?_
  refine step (k:=78) Row175.opt175_193 ?_
  refine step (k:=77) Row175.opt175_195 ?_
  refine step (k:=76) Row175.opt175_197 ?_
  refine step (k:=75) Row175.opt175_199 ?_
  refine step (k:=74) Row175.opt175_201 ?_
  refine step (k:=73) Row175.opt175_203 ?_
  refine step (k:=72) Row175.opt175_205 ?_
  refine step (k:=71) Row175.opt175_207 ?_
  refine step (k:=70) Row175.opt175_209 ?_
  refine step (k:=69) Row175.opt175_211 ?_
  refine step (k:=68) Row175.opt175_213 ?_
  refine step (k:=67) Row175.opt175_215 ?_
  refine step (k:=66) Row175.opt175_217 ?_
  refine step (k:=65) Row175.opt175_219 ?_
  refine step (k:=64) Row175.opt175_221 ?_
  refine step (k:=63) Row175.opt175_223 ?_
  refine step (k:=62) Row175.opt175_225 ?_
  refine step (k:=61) Row175.opt175_227 ?_
  refine step (k:=60) Row175.opt175_229 ?_
  refine step (k:=59) Row175.opt175_231 ?_
  refine step (k:=58) Row175.opt175_233 ?_
  refine step (k:=57) Row175.opt175_235 ?_
  refine step (k:=56) Row175.opt175_237 ?_
  refine step (k:=55) Row175.opt175_239 ?_
  refine step (k:=54) Row175.opt175_241 ?_
  refine step (k:=53) Row175.opt175_243 ?_
  refine step (k:=52) Row175.opt175_245 ?_
  refine step (k:=51) Row175.opt175_247 ?_
  refine step (k:=50) Row175.opt175_249 ?_
  refine step (k:=49) Row175.opt175_251 ?_
  refine step (k:=48) Row175.opt175_253 ?_
  refine step (k:=47) Row175.opt175_255 ?_
  refine step (k:=46) Row175.opt175_257 ?_
  refine step (k:=45) Row175.opt175_259 ?_
  refine step (k:=44) Row175.opt175_261 ?_
  refine step (k:=43) Row175.opt175_263 ?_
  refine step (k:=42) Row175.opt175_265 ?_
  refine step (k:=41) Row175.opt175_267 ?_
  refine step (k:=40) Row175.opt175_269 ?_
  refine step (k:=39) Row175.opt175_271 ?_
  refine step (k:=38) Row175.opt175_273 ?_
  refine step (k:=37) Row175.opt175_275 ?_
  refine step (k:=36) Row175.opt175_277 ?_
  refine step (k:=35) Row175.opt175_279 ?_
  refine step (k:=34) Row175.opt175_281 ?_
  refine step (k:=33) Row175.opt175_283 ?_
  refine step (k:=32) Row175.opt175_285 ?_
  refine step (k:=31) Row175.opt175_287 ?_
  refine step (k:=30) Row175.opt175_289 ?_
  refine step (k:=29) Row175.opt175_291 ?_
  refine step (k:=28) Row175.opt175_293 ?_
  refine step (k:=27) Row175.opt175_295 ?_
  refine step (k:=26) Row175.opt175_297 ?_
  refine step (k:=25) Row175.opt175_299 ?_
  refine step (k:=24) Row175.opt175_301 ?_
  refine step (k:=23) Row175.opt175_303 ?_
  refine step (k:=22) Row175.opt175_305 ?_
  refine step (k:=21) Row175.opt175_307 ?_
  refine step (k:=20) Row175.opt175_309 ?_
  refine step (k:=19) Row175.opt175_311 ?_
  refine step (k:=18) Row175.opt175_313 ?_
  refine step (k:=17) Row175.opt175_315 ?_
  refine step (k:=16) Row175.opt175_317 ?_
  refine step (k:=15) Row175.opt175_319 ?_
  refine step (k:=14) Row175.opt175_321 ?_
  refine step (k:=13) Row175.opt175_323 ?_
  refine step (k:=12) Row175.opt175_325 ?_
  refine step (k:=11) Row175.opt175_327 ?_
  refine step (k:=10) Row175.opt175_329 ?_
  refine step (k:=9) Row175.opt175_331 ?_
  refine step (k:=8) Row175.opt175_333 ?_
  refine step (k:=7) Row175.opt175_335 ?_
  refine step (k:=6) Row175.opt175_337 ?_
  refine step (k:=5) Row175.opt175_339 ?_
  refine step (k:=4) Row175.opt175_341 ?_
  refine step (k:=3) Row175.opt175_343 ?_
  refine step (k:=2) Row175.opt175_345 ?_
  refine step (k:=1) Row175.opt175_347 ?_
  refine step (k:=0) Row175.opt175_349 ?_
  exact stop _ _
theorem band191 : Band 191 191 96 := by
  refine step (k:=95) Row191.opt191_191 ?_
  refine step (k:=94) Row191.opt191_193 ?_
  refine step (k:=93) Row191.opt191_195 ?_
  refine step (k:=92) Row191.opt191_197 ?_
  refine step (k:=91) Row191.opt191_199 ?_
  refine step (k:=90) Row191.opt191_201 ?_
  refine step (k:=89) Row191.opt191_203 ?_
  refine step (k:=88) Row191.opt191_205 ?_
  refine step (k:=87) Row191.opt191_207 ?_
  refine step (k:=86) Row191.opt191_209 ?_
  refine step (k:=85) Row191.opt191_211 ?_
  refine step (k:=84) Row191.opt191_213 ?_
  refine step (k:=83) Row191.opt191_215 ?_
  refine step (k:=82) Row191.opt191_217 ?_
  refine step (k:=81) Row191.opt191_219 ?_
  refine step (k:=80) Row191.opt191_221 ?_
  refine step (k:=79) Row191.opt191_223 ?_
  refine step (k:=78) Row191.opt191_225 ?_
  refine step (k:=77) Row191.opt191_227 ?_
  refine step (k:=76) Row191.opt191_229 ?_
  refine step (k:=75) Row191.opt191_231 ?_
  refine step (k:=74) Row191.opt191_233 ?_
  refine step (k:=73) Row191.opt191_235 ?_
  refine step (k:=72) Row191.opt191_237 ?_
  refine step (k:=71) Row191.opt191_239 ?_
  refine step (k:=70) Row191.opt191_241 ?_
  refine step (k:=69) Row191.opt191_243 ?_
  refine step (k:=68) Row191.opt191_245 ?_
  refine step (k:=67) Row191.opt191_247 ?_
  refine step (k:=66) Row191.opt191_249 ?_
  refine step (k:=65) Row191.opt191_251 ?_
  refine step (k:=64) Row191.opt191_253 ?_
  refine step (k:=63) Row191.opt191_255 ?_
  refine step (k:=62) Row191.opt191_257 ?_
  refine step (k:=61) Row191.opt191_259 ?_
  refine step (k:=60) Row191.opt191_261 ?_
  refine step (k:=59) Row191.opt191_263 ?_
  refine step (k:=58) Row191.opt191_265 ?_
  refine step (k:=57) Row191.opt191_267 ?_
  refine step (k:=56) Row191.opt191_269 ?_
  refine step (k:=55) Row191.opt191_271 ?_
  refine step (k:=54) Row191.opt191_273 ?_
  refine step (k:=53) Row191.opt191_275 ?_
  refine step (k:=52) Row191.opt191_277 ?_
  refine step (k:=51) Row191.opt191_279 ?_
  refine step (k:=50) Row191.opt191_281 ?_
  refine step (k:=49) Row191.opt191_283 ?_
  refine step (k:=48) Row191.opt191_285 ?_
  refine step (k:=47) Row191.opt191_287 ?_
  refine step (k:=46) Row191.opt191_289 ?_
  refine step (k:=45) Row191.opt191_291 ?_
  refine step (k:=44) Row191.opt191_293 ?_
  refine step (k:=43) Row191.opt191_295 ?_
  refine step (k:=42) Row191.opt191_297 ?_
  refine step (k:=41) Row191.opt191_299 ?_
  refine step (k:=40) Row191.opt191_301 ?_
  refine step (k:=39) Row191.opt191_303 ?_
  refine step (k:=38) Row191.opt191_305 ?_
  refine step (k:=37) Row191.opt191_307 ?_
  refine step (k:=36) Row191.opt191_309 ?_
  refine step (k:=35) Row191.opt191_311 ?_
  refine step (k:=34) Row191.opt191_313 ?_
  refine step (k:=33) Row191.opt191_315 ?_
  refine step (k:=32) Row191.opt191_317 ?_
  refine step (k:=31) Row191.opt191_319 ?_
  refine step (k:=30) Row191.opt191_321 ?_
  refine step (k:=29) Row191.opt191_323 ?_
  refine step (k:=28) Row191.opt191_325 ?_
  refine step (k:=27) Row191.opt191_327 ?_
  refine step (k:=26) Row191.opt191_329 ?_
  refine step (k:=25) Row191.opt191_331 ?_
  refine step (k:=24) Row191.opt191_333 ?_
  refine step (k:=23) Row191.opt191_335 ?_
  refine step (k:=22) Row191.opt191_337 ?_
  refine step (k:=21) Row191.opt191_339 ?_
  refine step (k:=20) Row191.opt191_341 ?_
  refine step (k:=19) Row191.opt191_343 ?_
  refine step (k:=18) Row191.opt191_345 ?_
  refine step (k:=17) Row191.opt191_347 ?_
  refine step (k:=16) Row191.opt191_349 ?_
  refine step (k:=15) Row191.opt191_351 ?_
  refine step (k:=14) Row191.opt191_353 ?_
  refine step (k:=13) Row191.opt191_355 ?_
  refine step (k:=12) Row191.opt191_357 ?_
  refine step (k:=11) Row191.opt191_359 ?_
  refine step (k:=10) Row191.opt191_361 ?_
  refine step (k:=9) Row191.opt191_363 ?_
  refine step (k:=8) Row191.opt191_365 ?_
  refine step (k:=7) Row191.opt191_367 ?_
  refine step (k:=6) Row191.opt191_369 ?_
  refine step (k:=5) Row191.opt191_371 ?_
  refine step (k:=4) Row191.opt191_373 ?_
  refine step (k:=3) Row191.opt191_375 ?_
  refine step (k:=2) Row191.opt191_377 ?_
  refine step (k:=1) Row191.opt191_379 ?_
  refine step (k:=0) Row191.opt191_381 ?_
  exact stop _ _

theorem specialize {v s : ℕ} (h : Band v v ((v+1)/2))
    (hv : v%2=1) (hs : s%2=1) (lo : v ≤ s) (hi : s ≤ 2*v-1) : Optimal v s := by
  have a := h ((s-v)/2) (by omega)
  rwa [show v+2*((s-v)/2)=s by omega] at a

theorem all_rows {v s : ℕ}
    (hv : v ∈ [23, 27, 31, 35, 39, 45, 47, 53, 55, 57, 59, 61, 63, 65, 67, 165, 175, 191])
    (hs : s%2=1) (lo : v ≤ s) (hi : s ≤ 2*v-1) : Optimal v s := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact specialize band23 (by decide) hs lo hi
  · exact specialize band27 (by decide) hs lo hi
  · exact specialize band31 (by decide) hs lo hi
  · exact specialize band35 (by decide) hs lo hi
  · exact specialize band39 (by decide) hs lo hi
  · exact specialize band45 (by decide) hs lo hi
  · exact specialize band47 (by decide) hs lo hi
  · exact specialize band53 (by decide) hs lo hi
  · exact specialize band55 (by decide) hs lo hi
  · exact specialize band57 (by decide) hs lo hi
  · exact specialize band59 (by decide) hs lo hi
  · exact specialize band61 (by decide) hs lo hi
  · exact specialize band63 (by decide) hs lo hi
  · exact specialize band65 (by decide) hs lo hi
  · exact specialize band67 (by decide) hs lo hi
  · exact specialize band165 (by decide) hs lo hi
  · exact specialize band175 (by decide) hs lo hi
  · exact specialize band191 (by decide) hs lo hi
#print axioms all_rows
end Result
