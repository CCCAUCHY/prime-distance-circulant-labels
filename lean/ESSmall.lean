import ESHeight
import ESIndex

namespace EvenSlope
open ColumnTransfer FourCharts

def shortWord (a : List ℕ) (i : ℕ) := a[i]?.getD 0

abbrev Tiny (n m p : ℕ) (w : ℕ → ℕ) :=
  2 ≤ m ∧ 2*m ≤ n ∧ p.Prime ∧
  (∀ i : Fin n, w i<p) ∧
  (∀ i j : Fin n, (w i=w j → i.val=j.val) ∧
     (Original n m i j → Good (w i) (w j))) ∧
  Good (w (m-1)) (p+w 0) ∧ Good (p+w (n-1)) (w (n-m))

theorem tiny_check {n m : ℕ} (p : ℕ) (a : List ℕ)
    (test : Tiny n m p (shortWord a)) : Entry n m := by
  obtain ⟨hc,hn,pr,lo,e,l,r⟩ := test
  refine ⟨p,shortWord a,hc,hn,pr,?_,?_,fun i hi _ => lo ⟨i,hi⟩,l,r⟩
  · exact fun i j hi hj => (e ⟨i,hi⟩ ⟨j,hj⟩).1
  · exact fun i j hi hj => (e ⟨i,hi⟩ ⟨j,hj⟩).2

theorem smallM2 : Entry 14 4 := by
  apply tiny_check 17 [0,2,9,6,3,5,12,1,8,10,7,4,11,13]
  decide +kernel

theorem smallM3 : Entry 21 6 := by
  apply tiny_check 23 [0,5,16,18,15,4,11,22,9,20,17,6,8,19,2,13,10,3,1,12,7]
  decide +kernel

theorem smallP2 : Entry 18 4 := by
  apply tiny_check 19 [0,17,4,2,5,12,15,13,18,1,8,11,16,14,3,6,9,7]
  decide +kernel

theorem smallP3 : Entry 27 6 := by
  apply tiny_check 29 [0,2,5,12,25,6,11,9,22,17,28,23,16,14,19,24,26,21,18,1,8,13,15,10,7,20,3]
  decide +kernel

theorem small (t H : ℕ) (ht : 2 ≤ t) (hi : t ≤ 2) (line : Lines H t) :
    Entry (2*H) (2*t) ∧ Entry (3*H) (3*t) := by
  unfold Lines at line
  obtain rfl : t=2 := by omega
  rcases (show H=7 ∨ H=9 by omega) with rfl|rfl
  · exact ⟨smallM2,smallM3⟩
  · exact ⟨smallP2,smallP3⟩

end EvenSlope
#print axioms EvenSlope.small
