import CTGrid

namespace EvenSlope
open ColumnTransfer

abbrev Original (n m i j : ℕ) := Jump n i j 1 ∨ Jump n i j m

-- A word in original cyclic order. No divisibility by m is assumed.
structure Lift (n m p : ℕ) (w : ℕ → ℕ) : Prop where
  width : 2 ≤ m
  size : 2*m ≤ n
  prime : p.Prime
  inj : ∀ i j, i<n → j<n → w i=w j → i=j
  edges : ∀ i j, i<n → j<n → Original n m i j → Good (w i) (w j)
  low : ∀ i, i<n → (i<m ∨ n ≤ i+m) → w i < p
  left : Good (w (m-1)) (p+w 0)
  right : Good (p+w (n-1)) (w (n-m))

def insertEnds (n m p : ℕ) (w : ℕ → ℕ) (i : ℕ) :=
  if i<m then w i else if i<n+m then p+w (i-m) else w (i-2*m)

theorem climb {p : ℕ} (hp : p.Prime) (x : ℕ) : Good x (p+x) := by
  unfold Good
  rw [show ((x:ℤ)-↑(p+x)).natAbs=p by omega]
  exact hp

theorem height_step {n m p : ℕ} {w : ℕ → ℕ} (h : Lift n m p w) :
    Lift (n+2*m) m p (insertEnds n m p w) := by
  have hn := h.size
  have hc := h.width
  refine ⟨hc,by omega,h.prime,?_,?_,?_,?_,?_⟩
  · intro i j hi hj e
    unfold insertEnds at e
    split_ifs at e
    · exact h.inj i j (by omega) (by omega) e
    · have := h.low i (by omega) (by omega); omega
    · have := h.inj i (j-2*m) (by omega) (by omega) e; omega
    · have := h.low j (by omega) (by omega); omega
    · have := h.inj (i-m) (j-m) (by omega) (by omega) (Nat.add_left_cancel e); omega
    · have := h.low (j-2*m) (by omega) (by omega); omega
    · have := h.inj (i-2*m) j (by omega) (by omega) e; omega
    · have := h.low (i-2*m) (by omega) (by omega); omega
    · have := h.inj (i-2*m) (j-2*m) (by omega) (by omega) e; omega
  · intro i j hi hj e
    unfold insertEnds
    unfold Original Jump at e
    split_ifs
    · exact h.edges _ _ (by omega) (by omega) (by unfold Original Jump; omega)
    · rcases (show i=m-1 ∧ j-m=0 ∨ i=j-m by omega) with ⟨a,b⟩|a
      · rw [a,b]; exact h.left
      · rw [a]; exact climb h.prime _
    · omega
    · omega
    · exact (h.edges _ _ (by omega) (by omega) (by unfold Original Jump; omega)).shift p
    · rcases (show i-m=n-1 ∧ j-2*m=n-m ∨ i-m=j-2*m by omega) with ⟨a,b⟩|a
      · rw [a,b]; exact h.right
      · rw [a]; exact (climb h.prime _).symm
    · exact h.edges _ _ (by omega) (by omega) (by unfold Original Jump; omega)
    · omega
    · exact h.edges _ _ (by omega) (by omega) (by unfold Original Jump; omega)
  · intro i hi he
    unfold insertEnds
    split_ifs
    · exact h.low i (by omega) (by omega)
    · omega
    · exact h.low _ (by omega) (by omega)
  · unfold insertEnds
    rw [ite_eq_left (by omega),ite_eq_left (by omega)]
    exact h.left
  · unfold insertEnds
    rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]
    rw [show n+2*m-1-2*m=n-1 by omega,show n+2*m-m-2*m=n-m by omega]
    exact h.right

abbrev Entry (n m : ℕ) := ∃ p w, Lift n m p w

theorem height (n m : ℕ) (base : Entry n m) (u : ℕ) : PD (n+2*m*u) m := by
  have v : Entry (n+2*m*u) m := by
    induction u with
    | zero => simpa using base
    | succ u ih =>
      obtain ⟨p,w,a⟩ := ih
      rw [Nat.mul_succ,← Nat.add_assoc]
      exact ⟨p,_,height_step a⟩
  generalize n+2*m*u=N at v ⊢
  obtain ⟨p,w,h⟩ := v
  have hc := h.width
  have hn := h.size
  let _ : NeZero N := ⟨by omega⟩
  refine ⟨fun x => (w x.val : ℤ),?_,?_⟩
  · intro x y e
    change (w x.val : ℤ) = (w y.val : ℤ) at e
    exact ZMod.val_injective _ (h.inj _ _ (ZMod.val_lt x) (ZMod.val_lt y) (by omega))
  · intro x s hs
    have e := mod_step x s (by omega)
    have a : Original N m x.val (x+(s:ZMod N)).val := by
      unfold Original Jump
      unfold Jump at e
      omega
    exact (h.edges _ _ (ZMod.val_lt x) (ZMod.val_lt _) a).symm

end EvenSlope

#print axioms EvenSlope.height_step
#print axioms EvenSlope.height
