import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.SplitIfs

namespace ColumnTransfer

def PD (n k : ℕ) : Prop :=
  ∃ a : ZMod n → ℤ, Function.Injective a ∧
    ∀ x : ZMod n, ∀ s : ℕ, s=1 ∨ s=k →
      Nat.Prime (a (x+(s:ZMod n)) - a x).natAbs

abbrev Good (x y : ℕ) := Nat.Prime ((x:ℤ) - (y:ℤ)).natAbs

theorem Good.symm {x y : ℕ} (g : Good x y) : Good y x := by
  unfold Good
  rw [show ((y:ℤ)-x).natAbs = ((x:ℤ)-y).natAbs by omega]
  exact g

theorem Good.shift {x y : ℕ} (g : Good x y) (d : ℕ) : Good (d+x) (d+y) := by
  unfold Good
  rw [show ((↑(d+x):ℤ)-↑(d+y)).natAbs = ((x:ℤ)-y).natAbs by omega]
  exact g

-- Row j consists of original vertices r*j, ..., r*j+r-1.
-- The seam advances the row number, including the last-to-first row edge.
structure Grid (h r t : ℕ) (f : ℕ → ℕ → ℕ) : Prop where
  inj : ∀ j i z v, j<h → i<r → z<h → v<r → f j i = f z v → j=z ∧ i=v
  side : ∀ j i, j<h → i+1<r → Good (f j i) (f j (i+1))
  seam : ∀ j z, j<h → z<h → (j+1=z ∨ j+1=z+h) → Good (f j (r-1)) (f z 0)
  vertical : ∀ j i z, j<h → i<r → z<h → (j+t=z ∨ j+t=z+h) → Good (f j i) (f z i)

-- Quotient-remainder uniqueness for both the label layers and the vertices.
theorem digits {p d e x y : ℕ} (hx : x<p) (hy : y<p) (h : d*p+x=e*p+y) :
    d=e ∧ x=y := by
  rcases lt_trichotomy d e with l|l|l
  · have a := Nat.mul_le_mul_right p (show d+1≤e by omega)
    rw [Nat.add_mul,one_mul] at a
    omega
  · subst e; omega
  · have a := Nat.mul_le_mul_right p (show e+1≤d by omega)
    rw [Nat.add_mul,one_mul] at a
    omega

-- Transition of a flattened index, allowing one full wrap.
abbrev Jump (n x y s : ℕ) := x+s=y ∨ x+s=y+n

theorem wrap_digits {r h a i z v : ℕ} (hi : i<r) (hv : v<r)
    (e : a*r+i=z*r+v ∨ a*r+i=z*r+v+h*r) :
    i=v ∧ (a=z ∨ a=z+h) := by
  rcases e with e|e
  · obtain ⟨p,q⟩ := digits hi hv e
    exact ⟨q,.inl p⟩
  · have e' : a*r+i=(z+h)*r+v := by rw [Nat.add_mul]; omega
    obtain ⟨p,q⟩ := digits hi hv e'
    exact ⟨q,.inr p⟩

theorem forward {r h t j i z v : ℕ} {f : ℕ → ℕ → ℕ} (g : Grid h r t f)
    (hj : j<h) (hi : i<r) (hz : z<h) (hv : v<r)
    (e : Jump (h*r) (j*r+i) (z*r+v) 1) : Good (f j i) (f z v) := by
  unfold Jump at e
  by_cases hcol : i+1<r
  · obtain ⟨eq,he⟩ := wrap_digits (a:=j) (h:=h) (z:=z) hcol hv (by omega)
    have row : j=z := by omega
    rw [← eq,← row]
    exact g.side _ _ hj hcol
  · have e' : (j+1)*r+0=z*r+v ∨ (j+1)*r+0=z*r+v+h*r := by
      rw [Nat.add_mul,one_mul]
      omega
    obtain ⟨eq,he⟩ := wrap_digits (by omega) hv e'
    rw [← eq,show i=r-1 by omega]
    exact g.seam j z hj hz he

theorem upward {r h t j i z v : ℕ} {f : ℕ → ℕ → ℕ} (g : Grid h r t f)
    (hj : j<h) (hi : i<r) (hz : z<h) (hv : v<r)
    (e : Jump (h*r) (j*r+i) (z*r+v) (t*r)) : Good (f j i) (f z v) := by
  unfold Jump at e
  have e' : (j+t)*r+i=z*r+v ∨ (j+t)*r+i=z*r+v+h*r := by
    rw [Nat.add_mul]
    omega
  obtain ⟨col,row⟩ := wrap_digits hi hv e'
  rw [← col]
  exact g.vertical j i z hj hi hz row

def flatten (r : ℕ) (f : ℕ → ℕ → ℕ) (x : ℕ) :=
  f (x/r) (x%r)

theorem expand (x r : ℕ) : x/r*r+x%r=x := by
  rw [Nat.mul_comm,add_comm,Nat.mod_add_div]

theorem flat_inj {r h t x y : ℕ} {f : ℕ → ℕ → ℕ} (g : Grid h r t f)
    (hr : 0<r) (hx : x<h*r) (hy : y<h*r)
    (e : flatten r f x=flatten r f y) : x=y := by
  obtain ⟨q,m⟩ := g.inj _ _ _ _ ((Nat.div_lt_iff_lt_mul hr).mpr hx)
    (Nat.mod_lt x hr) ((Nat.div_lt_iff_lt_mul hr).mpr hy) (Nat.mod_lt y hr) e
  calc
    x = x/r*r+x%r := (expand x r).symm
    _ = y/r*r+y%r := by rw [q,m]
    _ = y := expand y r

theorem flat_edge {r h t x y s : ℕ} {f : ℕ → ℕ → ℕ} (g : Grid h r t f)
    (hr : 0<r) (hx : x<h*r) (hy : y<h*r)
    (hs : s=1 ∨ s=t*r) (e : Jump (h*r) x y s) :
    Good (flatten r f x) (flatten r f y) := by
  have a := (Nat.div_lt_iff_lt_mul hr).mpr hx
  have b := Nat.mod_lt x hr
  have c := (Nat.div_lt_iff_lt_mul hr).mpr hy
  have d := Nat.mod_lt y hr
  rcases hs with h|h <;> subst s
  · exact forward g a b c d (by rw [expand,expand]; exact e)
  · exact upward g a b c d (by rw [expand,expand]; exact e)

theorem mod_step {n : ℕ} [NeZero n] (x : ZMod n) (s : ℕ) (hs : s<n) :
    Jump n x.val (x+(s:ZMod n)).val s := by
  have hx := ZMod.val_lt x
  rw [ZMod.val_add,ZMod.val_natCast,Nat.mod_eq_of_lt hs]
  unfold Jump
  by_cases h : x.val+s<n
  · rw [Nat.mod_eq_of_lt h]; omega
  · rw [Nat.mod_eq_sub_mod (show n ≤ x.val+s by omega),
        Nat.mod_eq_of_lt (show x.val+s-n < n by omega)]
    omega

theorem of_grid {h r t : ℕ} {f : ℕ → ℕ → ℕ} (ht : 1 ≤ t) (hh : 2*t ≤ h)
    (hr : 2 ≤ r) (g : Grid h r t f) : PD (h*r) (t*r) := by
  have hr0 : 0<r := by omega
  have hlong : t*r < h*r :=
    Nat.mul_lt_mul_of_pos_right (by omega) hr0
  have hshort : 1 < h*r := by
    have e := Nat.mul_le_mul_right r (show 1≤h by omega)
    rw [one_mul] at e
    omega
  let _ : NeZero (h*r) := ⟨by omega⟩
  refine ⟨fun x => (flatten r f x.val : ℤ),?_,?_⟩
  · intro x y e
    change (flatten r f x.val : ℤ) = (flatten r f y.val : ℤ) at e
    exact ZMod.val_injective _ (flat_inj g hr0 (ZMod.val_lt x) (ZMod.val_lt y) (by omega))
  · intro x s hs
    have e := mod_step x s (by omega)
    exact (flat_edge g hr0 (ZMod.val_lt x) (ZMod.val_lt _) hs e).symm

end ColumnTransfer

#print axioms ColumnTransfer.of_grid
