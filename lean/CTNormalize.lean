import CTGrid
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Prime.Infinite

namespace ColumnTransfer

-- Translate an arbitrary integral witness by its minimum. Its new maximum
-- equals its original span. No injectivity, sign or density restriction
-- beyond the definition of PD is used.
theorem normalize {n k : ℕ} [NeZero n] (d : PD n k) :
    ∃ (p : ℕ) (b : ℕ → ℕ), p.Prime ∧ (∀ x, b x < p) ∧
      (∀ x y, x<n → y<n → b x=b y → x=y) ∧
      (∀ x y s, (s=1 ∨ s=k) → Jump n x y s → Good (b x) (b y)) := by
  obtain ⟨a,inj,edge⟩ := d
  obtain ⟨lo,_,minh⟩ := Finset.exists_min_image Finset.univ a Finset.univ_nonempty
  let f : ZMod n → ℕ := fun x => (a x - a lo).toNat
  have val (x : ZMod n) : (f x : ℤ) = a x-a lo :=
    Int.toNat_of_nonneg (sub_nonneg.mpr (minh _ (Finset.mem_univ _)))
  obtain ⟨hi,_,maxh⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  obtain ⟨p,hp,pr⟩ := Nat.exists_infinite_primes (f hi+1)
  refine ⟨p,fun x => f (x:ZMod n),pr,?_,?_,?_⟩
  · intro x
    exact lt_of_le_of_lt (maxh (x:ZMod n) (Finset.mem_univ _)) (by omega)
  · intro x y hx hy e
    change f (x:ZMod n) = f (y:ZMod n) at e
    have ex := val (x:ZMod n)
    rw [e,val] at ex
    have eq := inj (show a (x:ZMod n) = a (y:ZMod n) by omega)
    have w := congrArg ZMod.val eq
    simpa only [ZMod.val_natCast,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy] using w
  · intro x y s hs e
    have eq : (x:ZMod n)+(s:ZMod n) = (y:ZMod n) := by
      rw [← Nat.cast_add]
      rcases e with e|e
      · rw [e]
      · rw [e,Nat.cast_add,ZMod.natCast_self,add_zero]
    have g := edge (x:ZMod n) s hs
    rw [eq] at g
    apply Good.symm
    unfold Good
    rw [val,val]
    rwa [show a (y:ZMod n)-a lo-(a (x:ZMod n)-a lo) =
        a (y:ZMod n)-a (x:ZMod n) by omega]

theorem to_grid {h t c : ℕ} (ht : 1 ≤ t) (hh : 2*t ≤ h) (hc : 2 ≤ c)
    (d : PD (h*c) (t*c)) :
    ∃ (p : ℕ) (f : ℕ → ℕ → ℕ), p.Prime ∧ Grid h c t f ∧
      ∀ j i, j<h → i<c → f j i < p := by
  let _ : NeZero (h*c) := ⟨Nat.ne_of_gt (Nat.mul_pos (by omega) (by omega))⟩
  obtain ⟨p,b,pr,small,inj,edge⟩ := normalize d
  have bound (j i : ℕ) (hj : j<h) (hi : i<c) : j*c+i<h*c := by
    have e := Nat.mul_le_mul_right c (show j+1≤h by omega)
    rw [Nat.add_mul,one_mul] at e
    omega
  refine ⟨p,fun j i => b (j*c+i),pr,?_,fun j i _ _ => small _⟩
  constructor
  · intro j i z v hj hi hz hv eq
    exact digits hi hv (inj _ _ (bound j i hj hi) (bound z v hz hv) eq)
  · intro j i _ _
    exact edge _ _ 1 (.inl rfl) (.inl (by omega))
  · intro j z _ _ e
    apply edge _ _ 1 (.inl rfl)
    rcases e with e|e <;> have w := congrArg (fun a => a*c) e
    · change (j+1)*c=z*c at w
      rw [Nat.add_mul,one_mul] at w
      exact .inl (by omega)
    · change (j+1)*c=(z+h)*c at w
      rw [Nat.add_mul,Nat.add_mul,one_mul] at w
      exact .inr (by omega)
  · intro j i z _ _ _ e
    apply edge _ _ (t*c) (.inr rfl)
    rcases e with e|e <;> have w := congrArg (fun a => a*c) e
    · change (j+t)*c=z*c at w
      rw [Nat.add_mul] at w
      exact .inl (by omega)
    · change (j+t)*c=(z+h)*c at w
      rw [Nat.add_mul,Nat.add_mul] at w
      exact .inr (by omega)

end ColumnTransfer

#print axioms ColumnTransfer.normalize
#print axioms ColumnTransfer.to_grid
