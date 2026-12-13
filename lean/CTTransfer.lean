import CTNormalize

namespace ColumnTransfer

-- Two runs of u+1 columns followed by all old columns from 2 on.
def src (u i : ℕ) := if i ≤ u then 0 else if i ≤ 2*u+1 then 1 else i-2*u
def level (u i : ℕ) := if i ≤ u then i else if i ≤ 2*u+1 then 2*u+1-i else 0

def widen (u p : ℕ) (f : ℕ → ℕ → ℕ) (j i : ℕ) :=
  level u i * p + f j (src u i)

theorem src_lt {u i c : ℕ} (hc : 2 ≤ c) (hi : i<c+2*u) : src u i < c := by
  unfold src
  split_ifs <;> omega

theorem layer_inj {u i v : ℕ} (e : src u i = src u v) (l : level u i = level u v) :
    i=v := by
  unfold src at e
  unfold level at l
  split_ifs at e l <;> omega

theorem layer_step (u i : ℕ) :
    (src u i = src u (i+1) ∧ level u (i+1) = level u i+1) ∨
    (src u i = src u (i+1) ∧ level u i = level u (i+1)+1) ∨
    (src u (i+1) = src u i+1 ∧ level u (i+1) = level u i) := by
  unfold src level
  split_ifs <;> omega

theorem climb {p : ℕ} (hp : Nat.Prime p) (d x : ℕ) :
    Good (d*p+x) ((d+1)*p+x) := by
  unfold Good
  rw [Nat.add_mul,one_mul]
  have e : ((↑(d*p+x):ℤ) - ↑(d*p+p+x)).natAbs=p := by omega
  rw [e]
  exact hp

theorem first (u p : ℕ) (f : ℕ → ℕ → ℕ) (j : ℕ) :
    widen u p f j 0 = f j 0 := by simp [widen,src,level]

-- At width 2 the last label is Y at level 0. When c>2 it is in the tail.
theorem last {c : ℕ} (hc : 2 ≤ c) (u p : ℕ) (f : ℕ → ℕ → ℕ) (j : ℕ) :
    widen u p f j (c+2*u-1) = f j (c-1) := by
  have a : src u (c+2*u-1) = c-1 := by
    unfold src
    split_ifs <;> omega
  have b : level u (c+2*u-1) = 0 := by
    unfold level
    split_ifs <;> omega
  rw [widen,a,b,zero_mul,zero_add]

theorem wider {h t c p : ℕ} {f : ℕ → ℕ → ℕ} (hc : 2 ≤ c) (u : ℕ) (g : Grid h c t f)
    (hp : p.Prime) (lo : ∀ j i, j<h → i<c → f j i < p) :
    Grid h (c+2*u) t (widen u p f) := by
  constructor
  · intro j i z v hj hi hz hv e
    unfold widen at e
    obtain ⟨l,e'⟩ := digits (lo _ _ hj (src_lt hc hi)) (lo _ _ hz (src_lt hc hv)) e
    obtain ⟨row,col⟩ := g.inj _ _ _ _ hj (src_lt hc hi) hz (src_lt hc hv) e'
    exact ⟨row,layer_inj col l⟩
  · intro j i hj hi
    unfold widen
    rcases layer_step u i with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩
    · rw [a,b]; exact climb hp _ _
    · rw [a,b]; exact (climb hp _ _).symm
    · have hs := src_lt hc hi
      rw [a,b]
      exact (g.side j _ hj (by omega)).shift _
  · intro j z hj hz e
    rw [last hc,first]
    exact g.seam j z hj hz e
  · intro j i z hj hi hz e
    exact (g.vertical j (src u i) z hj (src_lt hc hi) hz e).shift _

theorem transfer (h t c u : ℕ) (ht : 1 ≤ t) (hh : 2*t ≤ h) (hc : 2 ≤ c) :
    PD (h*c) (t*c) → PD (h*(c+2*u)) (t*(c+2*u)) := by
  intro d
  obtain ⟨p,f,hp,g,lo⟩ := to_grid ht hh hc d
  exact of_grid ht hh (by omega) (wider hc u g hp lo)

end ColumnTransfer

#check ColumnTransfer.transfer
#print axioms ColumnTransfer.wider
#print axioms ColumnTransfer.transfer
