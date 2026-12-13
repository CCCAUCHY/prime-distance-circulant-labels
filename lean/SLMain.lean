import SLPull
import CTTransfer

namespace ThreeSlopes
open ColumnTransfer

theorem family (t r h : ℕ) (ht : 2 ≤ t) (hr : 2 ≤ r) (line : h=3*t-1 ∨ h=3*t+1) :
    PD (h*r) (t*r) := by
  have hh : 2*t ≤ h := by omega
  by_cases even : r%2=0
  · have a := transfer h t 2 ((r-2)/2) (by omega) hh (by decide) (two t h ht line)
    rw [show 2+2*((r-2)/2)=r by omega] at a
    exact a
  · have a := transfer h t 3 ((r-3)/2) (by omega) hh (by decide) (three t h ht line)
    rw [show 3+2*((r-3)/2)=r by omega] at a
    exact a

theorem both (t r : ℕ) (ht : 2 ≤ t) (hr : 2 ≤ r) :
    PD ((3*t-1)*r) (t*r) ∧ PD ((3*t+1)*r) (t*r) :=
  ⟨family t r _ ht hr (Or.inl rfl),family t r _ ht hr (Or.inr rfl)⟩

theorem original_coordinates (t r h : ℕ) (ht : 2 ≤ t) (hr : 2 ≤ r)
    (line : h=3*t-1 ∨ h=3*t+1) :
    ∃ a : ZMod (h*r) → ℤ, Function.Injective a ∧
      ∀ x : ZMod (h*r), ∀ s : ℕ, s=1 ∨ s=t*r →
        Nat.Prime (a (x+(s:ZMod (h*r))) - a x).natAbs :=
  family t r h ht hr line

theorem integer_parameters (t r h : ℤ) (ht : 2 ≤ t) (hr : 2 ≤ r)
    (line : h=3*t-1 ∨ h=3*t+1) :
    ∃ a : ZMod (h*r).toNat → ℤ, Function.Injective a ∧
      ∀ x : ZMod (h*r).toNat, ∀ s : ℤ, s=1 ∨ s=t*r →
        Nat.Prime (a (x+(s:ZMod (h*r).toNat)) - a x).natAbs := by
  have h0 : 0 ≤ h := by omega
  have t0 : 0 ≤ t := by omega
  have r0 : 0 ≤ r := by omega
  rw [Int.toNat_mul h0 r0]
  obtain ⟨a,inj,g⟩ := original_coordinates t.toNat r.toNat h.toNat
    (by omega) (by omega) (by omega)
  refine ⟨a,inj,?_⟩
  intro x s hs
  rcases hs with e|e
  · rw [e]
    simpa using g x 1 (Or.inl rfl)
  · rw [e]
    have cast : (↑(t*r) : ZMod (h.toNat*r.toNat)) =
        (↑(t.toNat*r.toNat) : ZMod (h.toNat*r.toNat)) := by
      rw [← Int.toNat_mul t0 r0,← Int.cast_natCast, Int.toNat_of_nonneg (mul_nonneg t0 r0)]
    rw [cast]
    exact g x _ (Or.inr rfl)

end ThreeSlopes

#check ThreeSlopes.family
#check ThreeSlopes.both
#check ThreeSlopes.original_coordinates
#check ThreeSlopes.integer_parameters
#print axioms ThreeSlopes.family
#print axioms ThreeSlopes.both
#print axioms ThreeSlopes.original_coordinates
#print axioms ThreeSlopes.integer_parameters
