import ESAll
import ESParam

namespace EvenSlope
open ColumnTransfer

-- A single prime pair is enough for the chosen t and every q, r, sign.
theorem family_with_pair (q t r h : ℕ) (hq : 2 ≤ q) (ht : 2 ≤ t) (hr : 2 ≤ r)
    (target : Target q t h) (pair : PairAbove (2000*(t+1))) : PD (h*r) (t*r) :=
  using_pair all_cases q t r h hq ht hr target pair

-- This is the sole external input for the unbounded statement.
theorem family (external : DHL50) (q t r h : ℕ) (hq : 2 ≤ q) (ht : 2 ≤ t) (hr : 2 ≤ r)
    (target : Target q t h) : PD (h*r) (t*r) :=
  family_with_pair q t r h hq ht hr target (from_DHL external _)

theorem both (external : DHL50) (q t r : ℕ) (hq : 2 ≤ q) (ht : 2 ≤ t) (hr : 2 ≤ r) :
    PD (((2*q)*t-1)*r) (t*r) ∧ PD (((2*q)*t+1)*r) (t*r) :=
  both_signs (q:=q) (t:=t) (r:=r) (fun h e => family external q t r h hq ht hr e)

theorem original_coordinates (external : DHL50) (q t r h : ℕ)
    (hq : 2 ≤ q) (ht : 2 ≤ t) (hr : 2 ≤ r)
    (target : h=(2*q)*t-1 ∨ h=(2*q)*t+1) :
    ∃ a : ZMod (h*r) → ℤ, Function.Injective a ∧
      ∀ x : ZMod (h*r), ∀ s : ℕ, s=1 ∨ s=t*r →
        Nat.Prime (a (x+(s:ZMod (h*r))) - a x).natAbs :=
  family external q t r h hq ht hr target

theorem integer_parameters (external : DHL50) (q t r h ε : ℤ)
    (hq : 2 ≤ q) (ht : 2 ≤ t) (hr : 2 ≤ r)
    (sign : ε = -1 ∨ ε = 1) (line : h=(2*q)*t+ε) :
    ∃ a : ZMod (h*r).toNat → ℤ, Function.Injective a ∧
      ∀ x : ZMod (h*r).toNat, ∀ s : ℤ, s=1 ∨ s=t*r →
        Nat.Prime (a (x+(s:ZMod (h*r).toNat)) - a x).natAbs :=
  integer_of_nat q t r h ε hq ht hr sign line (family external _ _ _ _)

end EvenSlope
#print EvenSlope.DHL50
#check EvenSlope.family_with_pair
#check EvenSlope.both
#check EvenSlope.original_coordinates
#check EvenSlope.integer_parameters
#print axioms EvenSlope.family_with_pair
#print axioms EvenSlope.both
#print axioms EvenSlope.original_coordinates
#print axioms EvenSlope.integer_parameters
