import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Fin.Basic

/-! The cycle with chords of length four; only edges impose conditions. -/
namespace DistanceFour

def IsLabeling (n : ℕ) (a : Fin n → ℤ) : Prop :=
  Function.Injective a ∧
    ∀ i : Fin n, ∀ s : ℕ, s = 1 ∨ s = 4 →
       Nat.Prime ((a ⟨(i.val + s) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩ - a i).natAbs)

def Admits (n : ℕ) : Prop := ∃ a : Fin n → ℤ, IsLabeling n a

end DistanceFour

