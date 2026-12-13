import DVPositive
import DVNoSix

namespace DivisiblePD
open ColumnTransfer

/-- Exact classification in the original cyclic coordinates. -/
theorem classification (h k : ℕ) (hh : 2 ≤ h) (hk : 2 ≤ k) :
    PD (h*k) k ↔ (h,k) ≠ (3,2) := by
  refine ⟨?_,positive h k hh hk⟩
  intro g e
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  exact NoSix.no_six g

theorem original_coordinates (h k : ℕ) (hh : 2 ≤ h) (hk : 2 ≤ k) :
    (∃ a : ZMod (h*k) → ℤ, Function.Injective a ∧
      ∀ x : ZMod (h*k), ∀ s : ℕ, s=1 ∨ s=k →
        Nat.Prime (a (x+(s:ZMod (h*k))) - a x).natAbs) ↔ (h,k) ≠ (3,2) :=
  classification h k hh hk

-- Literal integer parameters. In the stated range the modulus is positive.
theorem integer_parameters (h k : ℤ) (hh : 2 ≤ h) (hk : 2 ≤ k) :
    (∃ a : ZMod (h*k).toNat → ℤ, Function.Injective a ∧
      ∀ x : ZMod (h*k).toNat, ∀ s : ℤ, s=1 ∨ s=k →
        Nat.Prime (a (x+(s:ZMod (h*k).toNat)) - a x).natAbs) ↔ (h,k) ≠ (3,2) := by
  rw [Int.toNat_mul (by omega : 0 ≤ h) (by omega : 0 ≤ k)]
  have h' := original_coordinates h.toNat k.toNat (by omega) (by omega)
  have rhs : (h,k) ≠ (3,2) ↔ (h.toNat,k.toNat) ≠ (3,2) := by
    simp only [Ne,Prod.mk.injEq]
    omega
  rw [rhs,← h']
  constructor
  · rintro ⟨a,inj,g⟩
    refine ⟨a,inj,?_⟩
    intro x s hs
    rcases hs with rfl|rfl
    · simpa using g x 1 (Or.inl rfl)
    · have e : (k : ZMod (h.toNat*k.toNat)) = (k.toNat : ZMod (h.toNat*k.toNat)) := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega : 0≤k)]
      simpa only [e] using g x k (Or.inr rfl)
  · rintro ⟨a,inj,g⟩
    refine ⟨a,inj,?_⟩
    intro x s hs
    rcases hs with h1|h2
    · rw [h1]
      simpa using g x 1 (Or.inl rfl)
    · rw [h2]
      have e : (k : ZMod (h.toNat*k.toNat)) = (k.toNat : ZMod (h.toNat*k.toNat)) := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega : 0≤k)]
      rw [e]
      exact g x k.toNat (Or.inr rfl)

/-- Divisibility formulation with the original number of vertices. -/
theorem by_divisibility (n k : ℕ) (hk : 2 ≤ k) (hn : 2*k ≤ n) (hd : k ∣ n) :
    PD n k ↔ (n,k) ≠ (6,2) := by
  obtain ⟨h,rfl⟩ := hd
  rw [Nat.mul_comm k h] at hn ⊢
  have hh : 2 ≤ h := Nat.le_of_mul_le_mul_right hn (by omega : 0 < k)
  rw [classification h k hh hk]
  constructor
  · intro good e
    obtain ⟨a,b⟩ := Prod.mk.inj e
    subst k
    have : h=3 := by omega
    exact good (by rw [this])
  · intro good e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact good rfl

end DivisiblePD

#check DivisiblePD.classification
#check DivisiblePD.original_coordinates
#check DivisiblePD.integer_parameters
#print axioms DivisiblePD.classification
#print axioms DivisiblePD.original_coordinates
#print axioms DivisiblePD.integer_parameters
#check DivisiblePD.by_divisibility
#print axioms DivisiblePD.by_divisibility
