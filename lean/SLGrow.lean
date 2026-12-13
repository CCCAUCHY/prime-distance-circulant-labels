import CTGrid
import SLIndex

namespace ThreeSlopes
open ColumnTransfer

structure Ready (c n : ℕ) (w : ℕ → ℕ) : Prop where
  size : 6 ≤ n
  triples : c=3 → n%3=0
  inj : ∀ i j, i<n → j<n → w i=w j → i=j
  edges : ∀ i j, i<n → j<n → Edge c n i j → Good (w i) (w j)
  low : ∀ i, i<n → (i<3 ∨ n ≤ i+3) → w i<29
  left : ∀ i j, i<3 → j<3 → Forward c i (j+3) → Good (w i) (29+w j)
  right : ∀ i j, i<3 → j<3 → Forward c i (j+3) →
    Good (29+w (n-3+i)) (w (n-3+j))

def grow (n : ℕ) (w : ℕ → ℕ) (i : ℕ) :=
  if i<3 then w i else if i<n+3 then 29+w (i-3) else w (i-6)

-- A forward edge cannot skip the next triple. In particular an offset
-- 4 from the last layer of a triple is forbidden by its residue.
theorem extend {c n : ℕ} {w : ℕ → ℕ} (h : Ready c n w) :
    Ready c (n+6) (grow n w) := by
  have hn := h.size
  have ht := h.triples
  constructor
  · omega
  · intro e; have := ht e; omega
  · intro i j hi hj e
    unfold grow at e
    split_ifs at e
    · exact h.inj i j (by omega) (by omega) e
    · have := h.low i (by omega) (by omega); omega
    · have := h.inj i (j-6) (by omega) (by omega) e; omega
    · have := h.low j (by omega) (by omega); omega
    · have := h.inj (i-3) (j-3) (by omega) (by omega) (Nat.add_left_cancel e); omega
    · have := h.low (j-6) (by omega) (by omega); omega
    · have := h.inj (i-6) j (by omega) (by omega) e; omega
    · have := h.low (i-6) (by omega) (by omega); omega
    · have := h.inj (i-6) (j-6) (by omega) (by omega) e; omega
  · intro i j hi hj e
    have mod3 : c≠3 ∨ n%3=0 := by by_cases a : c=3; exact Or.inr (ht a); exact Or.inl a
    unfold Edge Forward at e
    unfold grow
    split_ifs
    · exact h.edges _ _ (by omega) (by omega) (Or.inl (by unfold Forward; omega))
    · exact h.left i (j-3) (by omega) (by omega) (by unfold Forward; omega)
    · omega
    · omega
    · exact (h.edges (i-3) (j-3) (by omega) (by omega)
        (Or.inl (by unfold Forward; omega))).shift 29
    · have k := h.right (i-n) (j-(n+3)) (by omega) (by omega) (by unfold Forward; omega)
      rw [show n-3+(i-n)=i-3 by omega,show n-3+(j-(n+3))=j-6 by omega] at k
      exact k
    · exact h.edges _ _ (by omega) (by omega) (Or.inr (by unfold Forward; omega))
    · omega
    · exact h.edges _ _ (by omega) (by omega) (Or.inl (by unfold Forward; omega))
  · intro i hi he
    unfold grow
    split_ifs
    · exact h.low i (by omega) (by omega)
    · omega
    · exact h.low _ (by omega) (by omega)
  · intro i j hi hj e
    unfold grow
    rw [ite_eq_left hi,ite_eq_left hj]
    exact h.left i j hi hj e
  · intro i j hi hj e
    unfold grow
    rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]
    rw [show n+6-3+i-6=n-3+i by omega,show n+6-3+j-6=n-3+j by omega]
    exact h.right i j hi hj e

theorem iterate {c n : ℕ} {w : ℕ → ℕ} (h : Ready c n w) (d : ℕ) :
    ∃ v, Ready c (n+6*d) v := by
  induction d with
  | zero => exact ⟨w,h⟩
  | succ d ih =>
    obtain ⟨v,hv⟩ := ih
    rw [show n+6*(d+1)=n+6*d+6 by omega]
    exact ⟨_,extend hv⟩

end ThreeSlopes

#print axioms ThreeSlopes.extend
#print axioms ThreeSlopes.iterate
