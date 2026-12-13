import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.SplitIfs
import Mathlib.Data.ZMod.Basic

namespace Six

def Edge (x y : ℕ) : Prop :=
  let d := ((x : ℤ) - (y : ℤ)).natAbs
  d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 7 ∨ d = 11 ∨ d = 13 ∨ d = 17

instance (x y : ℕ) : Decidable (Edge x y) := by unfold Edge; infer_instance

theorem ediff {x y : ℕ} (h : Edge x y) :
    Nat.Prime ((x : ℤ) - (y : ℤ)).natAbs ∧ ((x : ℤ) - (y : ℤ)).natAbs ≤ 17 := by
  unfold Edge at h
  generalize ((x : ℤ) - (y : ℤ)).natAbs = d at *
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem tr {x y : ℕ} (h : Edge x y) : Edge (x+17) (y+17) := by
  have : ((x+17 : ℕ) : ℤ) - ((y+17 : ℕ) : ℤ) = (x:ℤ) - y := by omega
  unfold Edge at *
  rw [this]
  exact h

theorem rise (x : ℕ) : Edge x (x+17) := by
  have eq : ((x:ℤ) - ((x+17 : ℕ) : ℤ)).natAbs = 17 := by omega
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr eq)))))

theorem fall (x : ℕ) : Edge (x+17) x := by
  have eq : (((x+17 : ℕ) : ℤ) - (x:ℤ)).natAbs = 17 := by omega
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr eq)))))

abbrev Step (n i j : ℕ) :=
  j=i+1 ∨ j=i+6 ∨ j+n=i+1 ∨ j+n=i+6

structure OK (n : ℕ) (w : ℕ → ℕ) : Prop where
  inj : ∀ i j, i<n → j<n → w i = w j → i=j
  edges : ∀ i j, i<n → j<n → Step n i j → Edge (w i) (w j)

structure Ready (n : ℕ) (w : ℕ → ℕ) : Prop extends OK n w where
  size : 12 ≤ n
  low : ∀ i, i<n → (i<6 ∨ n ≤ i+6) → w i < 17
  left : Edge (w 5) (w 0+17)
  right : Edge (w (n-1)+17) (w (n-6))

def grow (n : ℕ) (w : ℕ → ℕ) (i : ℕ) :=
  if i<6 then w i else if i<n+6 then w (i-6)+17 else w (i-12)

theorem extend {n : ℕ} {w : ℕ → ℕ} (h : Ready n w) : Ready (n+12) (grow n w) := by
  have hn := h.size
  constructor
  · constructor
    · intro i j hi hj e
      unfold grow at e
      split_ifs at e
      · exact h.inj i j (by omega) (by omega) e
      · have := h.low i (by omega) (by omega); omega
      · have := h.inj i (j-12) (by omega) (by omega) e; omega
      · have := h.low j (by omega) (by omega); omega
      · have := h.inj (i-6) (j-6) (by omega) (by omega) (by omega); omega
      · have := h.low (j-12) (by omega) (by omega); omega
      · have := h.inj (i-12) j (by omega) (by omega) e; omega
      · have := h.low (i-12) (by omega) (by omega); omega
      · have := h.inj (i-12) (j-12) (by omega) (by omega) e; omega
    · intro i j hi hj s
      unfold grow
      unfold Step at s
      split_ifs
      · exact h.edges _ _ (by omega) (by omega) (by unfold Step; omega)
      · rcases (show i=5 ∧ j=6 ∨ i=j-6 by omega) with ⟨rfl,rfl⟩|he
        · exact h.left
        · rw [he]; exact rise _
      · omega
      · omega
      · exact tr (h.edges _ _ (by omega) (by omega) (by unfold Step; omega))
      · rcases (show i-6=n-1 ∧ j-12=n-6 ∨ i-6=j-12 by omega) with ⟨e,f⟩|e
        · rw [e,f]; exact h.right
        · rw [e]; exact fall _
      · exact h.edges _ _ (by omega) (by omega) (by unfold Step; omega)
      · omega
      · exact h.edges _ _ (by omega) (by omega) (by unfold Step; omega)
  · omega
  · intro i hi hev
    unfold grow
    split_ifs
    · exact h.low i (by omega) (by omega)
    · omega
    · exact h.low _ (by omega) (by omega)
  · exact h.left
  · unfold grow
    rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]
    rw [show n+12-1-12=n-1 by omega,show n+12-6-12=n-6 by omega]
    exact h.right

end Six
