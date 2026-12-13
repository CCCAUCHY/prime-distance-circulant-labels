import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.SplitIfs
import Mathlib.Data.ZMod.Basic

namespace TwoThree

def Edge (x y : ℕ) : Prop :=
  let d := ((x : ℤ) - (y : ℤ)).natAbs
  d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 7 ∨ d = 11 ∨ d = 13 ∨ d = 17

instance (x y : ℕ) : Decidable (Edge x y) := by unfold Edge; infer_instance

theorem ediff {x y : ℕ} (h : Edge x y) :
    Nat.Prime ((x : ℤ) - (y : ℤ)).natAbs ∧ ((x : ℤ) - (y : ℤ)).natAbs ≤ 17 := by
  unfold Edge at h
  generalize ((x : ℤ) - (y : ℤ)).natAbs = d at *
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem tr {x y : ℕ} (h : Edge x y) : Edge (x+13) (y+13) := by
  have : ((x+13 : ℕ) : ℤ) - ((y+13 : ℕ) : ℤ) = (x:ℤ) - y := by omega
  unfold Edge at *
  rw [this]
  exact h

theorem rise (x : ℕ) : Edge x (x+13) := by
  unfold Edge
  omega

theorem fall (x : ℕ) : Edge (x+13) x := by
  unfold Edge
  omega

abbrev Step (n i j : ℕ) :=
  j=i+2 ∨ j=i+3 ∨ j+n=i+2 ∨ j+n=i+3

structure OK (n : ℕ) (w : ℕ → ℕ) : Prop where
  inj : ∀ i j, i<n → j<n → w i = w j → i=j
  edges : ∀ i j, i<n → j<n → Step n i j → Edge (w i) (w j)

-- The two boundary predicates cover the step-2 edges between
-- the outside triples and the translated copy. Step 3 costs exactly 13.
structure Ready (n : ℕ) (w : ℕ → ℕ) : Prop extends OK n w where
  size : 11 ≤ n
  low : ∀ i, i<n → (i<3 ∨ n ≤ i+3) → w i < 13
  left : ∀ r, r<2 → Edge (w (r+1)) (w r+13)
  right : ∀ r, n ≤ r+3 → r+1<n → Edge (w (r+1)+13) (w r)

def grow (n : ℕ) (w : ℕ → ℕ) (i : ℕ) :=
  if i<3 then w i else if i<n+3 then w (i-3)+13 else w (i-6)

theorem extend {n : ℕ} {w : ℕ → ℕ} (h : Ready n w) : Ready (n+6) (grow n w) := by
  have hn := h.size
  constructor
  · constructor
    · intro i j hi hj e
      unfold grow at e
      split_ifs at e
      · exact h.inj i j (by omega) (by omega) e
      · have := h.low i (by omega) (by omega); omega
      · have := h.inj i (j-6) (by omega) (by omega) e; omega
      · have := h.low j (by omega) (by omega); omega
      · have := h.inj (i-3) (j-3) (by omega) (by omega) (by omega); omega
      · have := h.low (j-6) (by omega) (by omega); omega
      · have := h.inj (i-6) j (by omega) (by omega) e; omega
      · have := h.low (i-6) (by omega) (by omega); omega
      · have := h.inj (i-6) (j-6) (by omega) (by omega) e; omega
    · intro i j hi hj s
      unfold grow
      unfold Step at s
      split_ifs
      · exact h.edges _ _ (by omega) (by omega) (by unfold Step; omega)
      · rcases (show i=(j-3)+1 ∨ i=j-3 by omega) with e|e
        · rw [e]; exact h.left _ (by omega)
        · rw [e]; exact rise _
      · omega
      · omega
      · exact tr (h.edges _ _ (by omega) (by omega) (by unfold Step; omega))
      · rcases (show i-3=(j-6)+1 ∨ i-3=j-6 by omega) with e|e
        · rw [e]; exact h.right _ (by omega) (by omega)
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
  · intro r hr
    unfold grow
    split_ifs <;> first | omega | exact h.left _ hr
  · intro r h₁ h₂
    unfold grow
    split_ifs <;> try omega
    rw [show r+1-6=(r-6)+1 by omega]
    exact h.right _ (by omega) (by omega)

end TwoThree
