import OSHeight
import SLIndex

namespace OddSlope
open ColumnTransfer ThreeSlopes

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

theorem small2M2 : Entry 10 4 := by
  apply tiny_check 29 [24,13,10,12,5,0,17,15,8,19]
  decide +kernel

theorem small2M3 : Entry 15 6 := by
  apply tiny_check 29 [0,19,14,12,15,26,23,21,16,5,2,7,10,8,13]
  decide +kernel

theorem small2P2 : Entry 14 4 := by
  apply tiny_check 29 [24,22,3,0,13,15,10,17,6,4,21,19,8,11]
  decide +kernel

theorem small2P3 : Entry 21 6 := by
  apply tiny_check 59 [0,31,36,39,37,42,5,2,55,52,50,45,34,15,26,29,48,43,41,44,13]
  decide +kernel

theorem small3M2 : Entry 16 6 := by
  apply tiny_check 59 [53,42,13,10,39,41,34,5,0,29,46,44,15,8,37,48]
  decide +kernel

theorem small3M3 : Entry 24 9 := by
  apply tiny_check 53 [41,34,15,10,29,42,45,40,33,36,5,2,39,32,35,52,47,44,7,0,31,50,37,30]
  decide +kernel

theorem small3P2 : Entry 20 6 := by
  apply tiny_check 59 [3,0,29,42,44,39,46,17,6,35,33,50,48,19,8,37,40,53,51,32]
  decide +kernel

theorem small3P3 : Entry 30 9 := by
  apply tiny_check 83 [0,31,68,61,64,81,76,73,36,5,2,39,58,71,74,69,62,65,34,15,10,29,60,79,66,59,70,63,44,7]
  decide +kernel

theorem small (t H : ℕ) (ht : 2 ≤ t) (hi : t ≤ 3) (line : Lines H t) :
    Entry (2*H) (2*t) ∧ Entry (3*H) (3*t) := by
  unfold Lines at line
  rcases (show t=2 ∨ t=3 by omega) with rfl|rfl
  · rcases (show H=5 ∨ H=7 by omega) with rfl|rfl
    · exact ⟨small2M2,small2M3⟩
    · exact ⟨small2P2,small2P3⟩
  · rcases (show H=8 ∨ H=10 by omega) with rfl|rfl
    · exact ⟨small3M2,small3M3⟩
    · exact ⟨small3P2,small3P3⟩

end OddSlope

#print axioms OddSlope.small
