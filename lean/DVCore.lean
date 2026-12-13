import CTGrid

namespace DivisiblePD
open ColumnTransfer

abbrev Step (n c i j : ℕ) := Jump n i j 1 ∨ Jump n i j c

structure OK (n c : ℕ) (w : ℕ → ℕ) : Prop where
  inj : ∀ i j, i<n → j<n → w i = w j → i=j
  edges : ∀ i j, i<n → j<n → Step n c i j → Good (w i) (w j)

-- Only the two boundary rows have to fit below p.
structure Ready (n c p : ℕ) (w : ℕ → ℕ) : Prop extends OK n c w where
  width : 2 ≤ c
  size : 2*c ≤ n
  prime : p.Prime
  low : ∀ i, i<n → (i<c ∨ n ≤ i+c) → w i < p
  left : Good (w (c-1)) (p+w 0)
  right : Good (p+w (n-1)) (w (n-c))

def grow (n c p : ℕ) (w : ℕ → ℕ) (i : ℕ) :=
  if i<c then w i else if i<n+c then p+w (i-c) else w (i-2*c)

theorem rise {p : ℕ} (hp : p.Prime) (x : ℕ) : Good x (p+x) := by
  unfold Good
  rw [show ((x:ℤ)-↑(p+x)).natAbs=p by omega]
  exact hp

-- Split source and target independently among the three intervals.
-- The last-to-first region retains *both* kinds of old wrap edges.
theorem extend {n c p : ℕ} {w : ℕ → ℕ} (h : Ready n c p w) :
    Ready (n+2*c) c p (grow n c p w) := by
  have hn := h.size
  have hc := h.width
  constructor
  · constructor
    · intro i j hi hj e
      unfold grow at e
      split_ifs at e
      · exact h.inj i j (by omega) (by omega) e
      · have := h.low i (by omega) (by omega); omega
      · have := h.inj i (j-2*c) (by omega) (by omega) e; omega
      · have := h.low j (by omega) (by omega); omega
      · have := h.inj (i-c) (j-c) (by omega) (by omega) (by omega); omega
      · have := h.low (j-2*c) (by omega) (by omega); omega
      · have := h.inj (i-2*c) j (by omega) (by omega) e; omega
      · have := h.low (i-2*c) (by omega) (by omega); omega
      · have := h.inj (i-2*c) (j-2*c) (by omega) (by omega) e; omega
    · intro i j hi hj e
      unfold grow
      unfold Step Jump at e
      split_ifs
      · exact h.edges _ _ (by omega) (by omega) (by unfold Step Jump; omega)
      · rcases (show i=c-1 ∧ j-c=0 ∨ i=j-c by omega) with ⟨a,b⟩|a
        · rw [a,b]; exact h.left
        · rw [a]; exact rise h.prime _
      · omega
      · omega
      · exact (h.edges _ _ (by omega) (by omega) (by unfold Step Jump; omega)).shift p
      · rcases (show i-c=n-1 ∧ j-2*c=n-c ∨ i-c=j-2*c by omega) with ⟨a,b⟩|a
        · rw [a,b]; exact h.right
        · rw [a]; exact (rise h.prime _).symm
      · exact h.edges _ _ (by omega) (by omega) (by unfold Step Jump; omega)
      · omega
      · exact h.edges _ _ (by omega) (by omega) (by unfold Step Jump; omega)
  · exact hc
  · omega
  · exact h.prime
  · intro i hi hev
    unfold grow
    split_ifs
    · exact h.low i (by omega) (by omega)
    · omega
    · exact h.low _ (by omega) (by omega)
  · unfold grow
    rw [ite_eq_left (by omega),ite_eq_left (by omega)]
    exact h.left
  · unfold grow
    rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]
    rw [show n+2*c-1-2*c=n-1 by omega,show n+2*c-c-2*c=n-c by omega]
    exact h.right

theorem of_ok {n c : ℕ} {w : ℕ → ℕ} (hc : 2 ≤ c) (hn : 2*c ≤ n)
    (h : OK n c w) : PD n c := by
  let _ : NeZero n := ⟨by omega⟩
  refine ⟨fun x => (w x.val : ℤ),?_,?_⟩
  · intro x y e
    change (w x.val : ℤ) = (w y.val : ℤ) at e
    exact ZMod.val_injective _ (h.inj _ _ (ZMod.val_lt x) (ZMod.val_lt y) (by omega))
  · intro x s hs
    have e := mod_step x s (by omega)
    have a : Step n c x.val (x+(s:ZMod n)).val := by
      unfold Step Jump
      unfold Jump at e
      omega
    exact (h.edges _ _ (ZMod.val_lt x) (ZMod.val_lt _) a).symm

theorem add_rows {b c p : ℕ} {w : ℕ → ℕ} (seed : Ready (b*c) c p w)
    (d : ℕ) : ∃ v, Ready ((b+2*d)*c) c p v := by
  induction d with
  | zero => simpa using (show ∃ v, Ready (b*c) c p v from ⟨w,seed⟩)
  | succ d ih =>
    obtain ⟨v,hv⟩ := ih
    rw [show b+2*(d+1)=b+2*d+2 by omega, Nat.add_mul (b+2*d) 2 c]
    exact ⟨_,extend hv⟩

theorem from_seed {b h c p : ℕ} {w : ℕ → ℕ}
    (seed : Ready (b*c) c p w) (eq : h=b+2*((h-b)/2)) : PD (h*c) c := by
  obtain ⟨v,hv⟩ := add_rows seed ((h-b)/2)
  rw [eq]
  exact of_ok hv.width hv.size hv.toOK

end DivisiblePD

#print axioms DivisiblePD.extend
#print axioms DivisiblePD.from_seed
