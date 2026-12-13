import TNCore

namespace ThreeNine

abbrev Test (n : ℕ) (w : ℕ → ℕ) : Prop :=
  ∀ i j : Fin n, (w i.val = w j.val → i.val=j.val) ∧
    (Step n i.val j.val → Edge (w i.val) (w j.val))

abbrev Strong (n : ℕ) (w : ℕ → ℕ) : Prop :=
  Test n w ∧ 21 ≤ n ∧ (∀ i : Fin n, i.val<9 ∨ n ≤ i.val+9 → w i.val < 67) ∧
    (∀ i : Fin 2, Edge (w (i.val+7)) (w i.val+67)) ∧
    (∀ i : Fin n, n ≤ i.val+9 → i.val+7 < n → Edge (w (i.val+7)+67) (w i.val))

theorem tested {n w} (h : Test n w) : OK n w :=
  ⟨fun i j hi hj => (h ⟨i,hi⟩ ⟨j,hj⟩).1,fun i j hi hj => (h ⟨i,hi⟩ ⟨j,hj⟩).2⟩

theorem checked {n w} (h : Strong n w) : Ready n w :=
  ⟨tested h.1,h.2.1,fun i hi => h.2.2.1 ⟨i,hi⟩,fun i hi => h.2.2.2.1 ⟨i,hi⟩,
    fun i h₁ h₂ => h.2.2.2.2 ⟨i,by omega⟩ h₁ h₂⟩

def read (l : List ℕ) (i : ℕ) := l[i]?.getD 0

set_option maxHeartbeats 4000000

def w21 := read [3,32,5,19,2,48,45,17,38,10,27,12,50,15,7,8,0,1,47,14,49]
theorem seed21 : Ready 21 w21 := by
  apply checked
  decide +kernel

def w27 := read [38,45,33,56,40,63,27,22,29,41,52,28,54,21,61,14,24,31,43,50,30,37,23,32,25,19,42]
theorem seed27 : Ready 27 w27 := by
  apply checked
  decide +kernel

def w33 := read [58,49,41,20,12,3,15,46,13,65,26,48,33,31,56,34,59,11,6,28,25,35,2,37,45,42,22,1,5,8,52,39,54]
theorem seed33 : Ready 33 w33 := by
  apply checked
  decide +kernel

theorem covered (t : ℕ) (ht : 2 ≤ t) : ∃ w, Ready (6*t+9) w := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    by_cases small : t<5
    · have cases : t=2 ∨ t=3 ∨ t=4 := by omega
      rcases cases with rfl|rfl|rfl
      · exact ⟨w21,seed21⟩
      · exact ⟨w27,seed27⟩
      · exact ⟨w33,seed33⟩
    obtain ⟨w,h⟩ := ih (t-3) (by omega) (by omega)
    rw [show 6*t+9 = 6*(t-3)+9+18 by omega]
    exact ⟨_,extend h⟩

end ThreeNine

#print axioms ThreeNine.seed21
#print axioms ThreeNine.seed27
#print axioms ThreeNine.seed33
#print axioms ThreeNine.covered
