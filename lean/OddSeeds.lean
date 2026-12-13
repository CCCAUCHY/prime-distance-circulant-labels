import OddCore

namespace TwoThree

abbrev Test (n : ℕ) (w : ℕ → ℕ) : Prop :=
  ∀ i j : Fin n, (w i.val = w j.val → i.val=j.val) ∧
    (Step n i.val j.val → Edge (w i.val) (w j.val))

abbrev Strong (n : ℕ) (w : ℕ → ℕ) : Prop :=
  Test n w ∧ 11 ≤ n ∧ (∀ i : Fin n, i.val<3 ∨ n ≤ i.val+3 → w i.val < 13) ∧
    (∀ i : Fin 2, Edge (w (i.val+1)) (w i.val+13)) ∧
    (∀ i : Fin n, n ≤ i.val+3 → i.val+1 < n → Edge (w (i.val+1)+13) (w i.val))

theorem tested {n w} (h : Test n w) : OK n w :=
  ⟨fun i j hi hj => (h ⟨i,hi⟩ ⟨j,hj⟩).1,fun i j hi hj => (h ⟨i,hi⟩ ⟨j,hj⟩).2⟩

theorem checked {n w} (h : Strong n w) : Ready n w :=
  ⟨tested h.1,h.2.1,fun i hi => h.2.2.1 ⟨i,hi⟩,fun i hi => h.2.2.2.1 ⟨i,hi⟩,
    fun i h₁ h₂ => h.2.2.2.2 ⟨i,by omega⟩ h₁ h₂⟩

def read (l : List ℕ) (i : ℕ) := l[i]?.getD 0

def w11 := read [0,6,2,3,19,5,14,16,7,11,9]
theorem seed11 : Ready 11 w11 := by
  apply checked
  decide +kernel

def w13 := read [0,6,2,3,19,5,16,12,18,14,7,11,9]
theorem seed13 : Ready 13 w13 := by
  apply checked
  decide +kernel

def w15 := read [0,6,2,17,13,4,10,15,21,12,18,14,7,11,9]
theorem seed15 : Ready 15 w15 := by
  apply checked
  decide +kernel

theorem covered (n : ℕ) (hn : 11 ≤ n) (odd : n%2=1) : ∃ w, Ready n w := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : n < 17
    · have disj : n = 11 ∨ n = 13 ∨ n = 15 := by omega
      rcases disj with rfl|rfl|rfl
      · exact ⟨w11,seed11⟩
      · exact ⟨w13,seed13⟩
      · exact ⟨w15,seed15⟩
    obtain ⟨w,hw⟩ := ih (n-6) (by omega) (by omega) (by omega)
    have e := extend hw
    rw [Nat.sub_add_cancel (show 6 ≤ n by omega)] at e
    exact ⟨_,e⟩

end TwoThree

#print axioms TwoThree.extend
#print axioms TwoThree.covered
