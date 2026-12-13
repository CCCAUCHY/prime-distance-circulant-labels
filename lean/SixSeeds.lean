import SixCore
namespace Six

set_option maxHeartbeats 3000000

abbrev Test (n : ℕ) (w : ℕ → ℕ) : Prop :=
  ∀ i j : Fin n, (w i.val = w j.val → i.val=j.val) ∧
    (Step n i.val j.val → Edge (w i.val) (w j.val))

abbrev Strong (n : ℕ) (w : ℕ → ℕ) : Prop :=
  Test n w ∧ 12 ≤ n ∧ (∀ i : Fin n, i.val<6 ∨ n ≤ i.val+6 → w i.val < 17) ∧
    Edge (w 5) (w 0+17) ∧ Edge (w (n-1)+17) (w (n-6))

theorem tested {n w} (h : Test n w) : OK n w :=
  ⟨fun i j hi hj => (h ⟨i,hi⟩ ⟨j,hj⟩).1,fun i j hi hj => (h ⟨i,hi⟩ ⟨j,hj⟩).2⟩

theorem checked {n w} (h : Strong n w) : Ready n w :=
  ⟨tested h.1,h.2.1,fun i hi => h.2.2.1 ⟨i,hi⟩,h.2.2.2.1,h.2.2.2.2⟩

def read (l : List ℕ) (i : ℕ) := l[i]?.getD 0

def w14 := read [0,2,9,6,3,10,7,4,11,13,16,23,20,17]
theorem seed14 : OK 14 w14 := by
  apply tested
  decide +kernel

def w15 := read [0,2,9,11,8,10,7,4,6,13,15,12,14,1,3]
theorem seed15 : Ready 15 w15 := by
  apply checked
  decide +kernel

def w16 := read [0,2,9,11,8,10,5,7,4,6,13,15,12,14,1,3]
theorem seed16 : Ready 16 w16 := by
  apply checked
  decide +kernel

def w17 := read [1,12,15,13,16,11,6,19,17,10,3,14,9,2,0,5,8]
theorem seed17 : Ready 17 w17 := by
  apply checked
  decide +kernel

def w18 := read [0,11,14,16,13,15,2,9,12,5,8,10,7,4,1,3,6,17]
theorem seed18 : OK 18 w18 := by
  apply tested
  decide +kernel

def w19 := read [4,9,2,15,12,14,17,6,13,18,1,3,0,11,16,5,8,10,7]
theorem seed19 : Ready 19 w19 := by
  apply checked
  decide +kernel

def w20 := read [0,2,9,11,8,10,17,19,16,18,5,7,4,6,13,15,12,14,1,3]
theorem seed20 : Ready 20 w20 := by
  apply checked
  decide +kernel

def w21 := read [0,2,4,1,3,10,17,19,21,18,16,13,15,12,14,11,9,6,8,5,7]
theorem seed21 : Ready 21 w21 := by
  apply checked
  decide +kernel

def w22 := read [0,2,5,7,4,6,17,19,16,9,11,8,10,21,18,20,13,15,12,14,1,3]
theorem seed22 : Ready 22 w22 := by
  apply checked
  decide +kernel

def w23 := read [1,4,2,5,12,15,18,11,9,16,19,17,20,13,6,23,21,14,7,0,3,10,8]
theorem seed23 : Ready 23 w23 := by
  apply checked
  decide +kernel

def w24 := read [0,5,12,15,8,6,11,22,17,10,21,23,16,19,14,7,18,20,13,2,9,4,1,3]
theorem seed24 : Ready 24 w24 := by
  apply checked
  decide +kernel

def w25 := read [0,3,6,9,12,10,13,20,23,16,19,17,15,18,25,14,21,24,22,11,8,1,4,7,5]
theorem seed25 : Ready 25 w25 := by
  apply checked
  decide +kernel

def w26 := read [0,2,5,16,9,4,17,19,22,29,12,15,28,21,24,26,23,20,25,18,11,13,10,3,14,7]
theorem seed26 : Ready 26 w26 := by
  apply checked
  decide +kernel

def w30 := read [1,3,0,2,7,5,18,20,17,4,9,22,25,27,24,11,6,19,12,29,26,28,23,21,14,16,13,15,10,8]
theorem seed30 : Ready 30 w30 := by
  apply checked
  decide +kernel

end Six
