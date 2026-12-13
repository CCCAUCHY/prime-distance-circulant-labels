import SLSeeds

namespace ThreeSlopes
open ColumnTransfer

-- Compose the chart on canonical representatives with the finite word.
-- Linked includes the reverse direction, since the prime distance is symmetric.
theorem pullback {c n k : ℕ} {w : ℕ → ℕ} (a : Ready c n w) (hk : k<n)
    (f : ℕ → ℕ) (range_ok : ∀ {x}, x<n → f x<n)
    (one_to_one : ∀ {x y}, x<n → y<n → f x=f y → x=y)
    (mapped : ∀ {x y s}, x<n → y<n → (s=1 ∨ s=k) → Lands n x y s →
      Linked c n (f x) (f y)) : PD n k := by
  have size := a.size
  let _ : NeZero n := ⟨by omega⟩
  refine ⟨fun x => (w (f x.val) : ℤ),?_,?_⟩
  · intro x y e
    change (w (f x.val) : ℤ)=(w (f y.val) : ℤ) at e
    have hx := ZMod.val_lt x
    have hy := ZMod.val_lt y
    exact ZMod.val_injective _ (one_to_one hx hy (a.inj _ _ (range_ok hx) (range_ok hy) (by omega)))
  · intro x s hs
    have hx := ZMod.val_lt x
    have hy := ZMod.val_lt (x+(s:ZMod n))
    have e := mod_step x s (by omega)
    rcases mapped hx hy hs e with forward|backward
    · exact (a.edges _ _ (range_ok hx) (range_ok hy) forward).symm
    · exact a.edges _ _ (range_ok hy) (range_ok hx) backward

theorem two (t h : ℕ) (ht : 2 ≤ t) (line : Lines h t) : PD (h*2) (t*2) := by
  rw [Nat.mul_comm h 2,Nat.mul_comm t 2]
  obtain ⟨w,a⟩ := allA t h ht line
  exact pullback a (by unfold Lines at line; omega) (chartA h)
    (fun hx => rangeA hx) (fun hx hy e => injA ht line hx hy e)
    (fun hx hy hs e => edgeA ht line hx hy hs e)

theorem three (t h : ℕ) (ht : 2 ≤ t) (line : Lines h t) : PD (h*3) (t*3) := by
  rw [Nat.mul_comm h 3,Nat.mul_comm t 3]
  obtain ⟨w,a⟩ := allB h (by unfold Lines at line; omega)
  exact pullback a (by unfold Lines at line; omega) (chartB h)
    (fun hx => rangeB hx) (fun hx hy e => injB ht line hx hy e)
    (fun hx hy hs e => edgeB ht line hx hy hs e)

end ThreeSlopes

#check ThreeSlopes.two
#check ThreeSlopes.three
#print axioms ThreeSlopes.two
#print axioms ThreeSlopes.three
