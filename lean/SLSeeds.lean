import SLGrow

namespace ThreeSlopes
open ColumnTransfer

def readWord (l : List ℕ) (i : ℕ) := l[i]?.getD 0

abbrev Test (c n : ℕ) (w : ℕ → ℕ) :=
  6 ≤ n ∧ (c=3 → n%3=0) ∧
  (∀ i j : Fin n, (w i=w j → i.val=j.val) ∧ (Edge c n i j → Good (w i) (w j))) ∧
  (∀ i : Fin n, i.val<3 ∨ n ≤ i.val+3 → w i<29) ∧
  (∀ i j : Fin 3, Forward c i (j.val+3) →
    Good (w i) (29+w j) ∧ Good (29+w (n-3+i.val)) (w (n-3+j.val)))

theorem checked {c n : ℕ} {w : ℕ → ℕ} (test : Test c n w) : Ready c n w := by
  obtain ⟨s,d,a,l,b⟩ := test
  exact ⟨s,d,fun i j hi hj => (a ⟨i,hi⟩ ⟨j,hj⟩).1,
    fun i j hi hj => (a ⟨i,hi⟩ ⟨j,hj⟩).2,fun i hi => l ⟨i,hi⟩,
    fun i j hi hj e => (b ⟨i,hi⟩ ⟨j,hj⟩ e).1,
    fun i j hi hj e => (b ⟨i,hi⟩ ⟨j,hj⟩ e).2⟩

theorem seed10 : Ready 2 10 (readWord [8,0,10,19,17,12,24,15,5,13]) := by
  apply checked
  decide +kernel

theorem seed14 : Ready 2 14 (readWord [8,0,6,11,13,4,24,15,21,22,10,19,3,17]) := by
  apply checked
  decide +kernel

theorem seed15 : Ready 3 15 (readWord [0,2,26,23,19,7,10,21,14,12,8,16,5,15,13]) := by
  apply checked
  decide +kernel

theorem seed18 : Ready 3 18 (readWord [0,2,10,3,13,21,8,6,16,11,1,23,18,4,12,5,15,7]) := by
  apply checked
  decide +kernel

theorem allA (t h : ℕ) (ht : 2 ≤ t) (line : Lines h t) :
    ∃ w, Ready 2 (2*h) w := by
  rcases line with minus|plus
  · rw [show 2*h=10+6*(t-2) by omega]
    exact iterate seed10 (t-2)
  · rw [show 2*h=14+6*(t-2) by omega]
    exact iterate seed14 (t-2)

-- This auxiliary graph is available also when h is a multiple of three.
-- Coprimality is used only in the final map to the original graph.
theorem allB (h : ℕ) (hh : 5 ≤ h) : ∃ w, Ready 3 (3*h) w := by
  by_cases even : h%2=0
  · rw [show 3*h=18+6*((h-6)/2) by omega]
    exact iterate seed18 ((h-6)/2)
  · rw [show 3*h=15+6*((h-5)/2) by omega]
    exact iterate seed15 ((h-5)/2)

end ThreeSlopes

#print axioms ThreeSlopes.allA
#print axioms ThreeSlopes.allB
