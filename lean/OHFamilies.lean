import OHSeedsA
import OHSeedsB
import OHSeedsC3
import OHSeedsC5
import OHSeedsR

namespace OddHeight.Strip
set_option maxHeartbeats 1600000

theorem hasA1 (H : ℕ) (lb : 9≤H) (odd : H%2=1) : Has (A 1) H := by
  exact extend seedA1_9 H (by omega)

theorem hasA2 (H : ℕ) (lb : 9≤H) (odd : H%2=1) : Has (A 2) H := by
  by_cases c9 : H%4=1
  · exact extend seedA2_9 H (by omega)
  exact extend seedA2_11 H (by omega)

theorem hasA3 (H : ℕ) (lb : 9≤H) (res : H%6=1 ∨ H%6=5) : Has (A 3) H := by
  by_cases c11 : H%6=5
  · exact extend seedA3_11 H (by omega)
  exact extend seedA3_13 H (by omega)

theorem hasB14 (H : ℕ) (lb : 10≤H) (res : H%4=2) : Has B14 H := by
  by_cases c10 : H%8=2
  · exact extend seedB14_10 H (by omega)
  exact extend seedB14_14 H (by omega)

theorem hasB23 (H : ℕ) (lb : 10≤H) (res : H%6=2 ∨ H%6=4) : Has B23 H := by
  by_cases c10 : H%6=4
  · exact extend seedB23_10 H (by omega)
  exact extend seedB23_14 H (by omega)

theorem hasC3 (H : ℕ) (lb : 13≤H) (odd : H%2=1) : Has (C 3) H := by
  by_cases c13 : H%6=1
  · exact extend seedC3_13 H (by omega)
  by_cases c15 : H%6=3
  · exact extend seedC3_15 H (by omega)
  exact extend seedC3_17 H (by omega)

theorem hasC5 (H : ℕ) (lb : 11≤H) (odd : H%2=1) : Has (C 5) H := by
  by_cases c11 : H%10=1
  · exact extend seedC5_11 H (by omega)
  by_cases c13 : H%10=3
  · exact extend seedC5_13 H (by omega)
  by_cases c15 : H%10=5
  · exact extend seedC5_15 H (by omega)
  by_cases c17 : H%10=7
  · exact extend seedC5_17 H (by omega)
  exact extend seedC5_19 H (by omega)

theorem hasRPlus (H : ℕ) (lb : 7≤H) (odd : H%2=1) : Has (R 1) H := by
  exact extend seedRPlus_7 H (by omega)

theorem hasRMinus (H : ℕ) (lb : 7≤H) (odd : H%2=1) : Has (R 5) H := by
  exact extend seedRMinus_7 H (by omega)

end OddHeight.Strip
#print axioms OddHeight.Strip.hasA1
#print axioms OddHeight.Strip.hasA2
#print axioms OddHeight.Strip.hasA3
#print axioms OddHeight.Strip.hasB14
#print axioms OddHeight.Strip.hasB23
#print axioms OddHeight.Strip.hasC3
#print axioms OddHeight.Strip.hasC5
#print axioms OddHeight.Strip.hasRPlus
#print axioms OddHeight.Strip.hasRMinus
