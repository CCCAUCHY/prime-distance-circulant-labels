import OSCombine
import OF0

namespace OddSlope
open ColumnTransfer

theorem million (q t r h : ℕ) (hq : 1 ≤ q) (ht : 2 ≤ t) (hi : t ≤ 1000000)
    (hr : 2 ≤ r) (target : Target q t h) : PD (h*r) (t*r) :=
  via_pair q t r h 2000002171 6 hq ht hr target set1 (by omega) explicit_pair.1 explicit_pair.2

theorem million_both (q t r : ℕ) (hq : 1 ≤ q) (ht : 2 ≤ t) (hi : t ≤ 1000000)
    (hr : 2 ≤ r) :
    PD (((2*q+1)*t-1)*r) (t*r) ∧ PD (((2*q+1)*t+1)*r) (t*r) :=
  both_signs (q:=q) (t:=t) (r:=r) (fun h e => million q t r h hq ht hi hr e)

end OddSlope

#check OddSlope.million_both
#print axioms OddSlope.million_both
