import CTGrid

namespace ThreeNine

abbrev Edge (x y : ℕ) :=
  Nat.Prime ((x:ℤ)-y).natAbs ∧ ((x:ℤ)-y).natAbs ≤ 103

theorem tr {x y : ℕ} (h : Edge x y) : Edge (x+67) (y+67) := by
  unfold Edge
  rw [show ((↑(x+67):ℤ)-↑(y+67)).natAbs = ((x:ℤ)-y).natAbs by omega]
  exact h

theorem flip {x y : ℕ} (h : Edge x y) : Edge y x := by
  unfold Edge
  rw [show ((y:ℤ)-x).natAbs = ((x:ℤ)-y).natAbs by omega]
  exact h

theorem rise (x : ℕ) : Edge x (x+67) := by
  unfold Edge
  rw [show ((x:ℤ)-↑(x+67)).natAbs = 67 by omega]
  decide

theorem fall (x : ℕ) : Edge (x+67) x := flip (rise x)

abbrev Step (n i j : ℕ) :=
  j=i+2 ∨ j=i+9 ∨ j+n=i+2 ∨ j+n=i+9

structure OK (n : ℕ) (w : ℕ → ℕ) : Prop where
  inj : ∀ i j, i<n → j<n → w i = w j → i=j
  edges : ∀ i j, i<n → j<n → Step n i j → Edge (w i) (w j)

-- The two boundary predicates cover the step-2 edges between
-- the outside blocks of nine and the translated copy. Step 9 costs exactly 67.
structure Ready (n : ℕ) (w : ℕ → ℕ) : Prop extends OK n w where
  size : 21 ≤ n
  low : ∀ i, i<n → (i<9 ∨ n ≤ i+9) → w i < 67
  left : ∀ r, r<2 → Edge (w (r+7)) (w r+67)
  right : ∀ r, n ≤ r+9 → r+7<n → Edge (w (r+7)+67) (w r)

def grow (n : ℕ) (w : ℕ → ℕ) (i : ℕ) :=
  if i<9 then w i else if i<n+9 then w (i-9)+67 else w (i-18)

theorem extend {n : ℕ} {w : ℕ → ℕ} (h : Ready n w) : Ready (n+18) (grow n w) := by
  have hn := h.size
  constructor
  · constructor
    · intro i j hi hj e
      unfold grow at e
      split_ifs at e
      · exact h.inj i j (by omega) (by omega) e
      · have := h.low i (by omega) (by omega); omega
      · have := h.inj i (j-18) (by omega) (by omega) e; omega
      · have := h.low j (by omega) (by omega); omega
      · have := h.inj (i-9) (j-9) (by omega) (by omega) (by omega); omega
      · have := h.low (j-18) (by omega) (by omega); omega
      · have := h.inj (i-18) j (by omega) (by omega) e; omega
      · have := h.low (i-18) (by omega) (by omega); omega
      · have := h.inj (i-18) (j-18) (by omega) (by omega) e; omega
    · intro i j hi hj s
      unfold grow
      unfold Step at s
      split_ifs
      · exact h.edges _ _ (by omega) (by omega) (by unfold Step; omega)
      · rcases (show i=(j-9)+7 ∨ i=j-9 by omega) with e|e
        · rw [e]; exact h.left _ (by omega)
        · rw [e]; exact rise _
      · omega
      · omega
      · exact tr (h.edges _ _ (by omega) (by omega) (by unfold Step; omega))
      · rcases (show i-9=(j-18)+7 ∨ i-9=j-18 by omega) with e|e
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
    rw [show r+7-18=(r-18)+7 by omega]
    exact h.right _ (by omega) (by omega)

end ThreeNine

#print axioms ThreeNine.extend
