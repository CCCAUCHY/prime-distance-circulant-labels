import Proof.Seeds
import Mathlib.Data.ZMod.Basic

/-!
The natural and modular vertex models agree.  The modular formulation
uses all four directions.  It places no restriction at all on non-edges.
-/
namespace DistanceFour

def PrimeCirculant (n : ℕ) : Prop :=
  ∃ a : ZMod n → ℤ, Function.Injective a ∧
    ∀ i j : ZMod n, (j=i+1 ∨ j=i+4 ∨ i=j+1 ∨ i=j+4) →
      Nat.Prime (a j - a i).natAbs

theorem graph_iff (n : ℕ) (hn : 10 ≤ n) : Admits n ↔ PrimeCirculant n := by
  let : NeZero n := ⟨by omega⟩
  have rev (x y : ℤ) : (x-y).natAbs = (y-x).natAbs := by omega
  constructor
  · rintro ⟨a, ha, hp⟩
    let rep (i : ZMod n) : Fin n := ⟨i.val, i.val_lt⟩
    have fwd (i : ZMod n) (s : ℕ) (hs : s=1 ∨ s=4) :
        Nat.Prime (a (rep (i+(s:ZMod n))) - a (rep i)).natAbs := by
      have eq : rep (i+(s:ZMod n)) =
          (⟨((rep i).val+s) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) := by
        apply Fin.ext
        change (i+(s:ZMod n)).val = (i.val+s) % n
        rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt (show s<n by omega)]
      rw [eq]
      exact hp (rep i) s hs
    refine ⟨fun i => a (rep i), ?_, ?_⟩
    · intro i j e
      exact ZMod.val_injective n (congrArg Fin.val (ha e))
    · intro i j h
      rcases h with rfl|rfl|rfl|rfl
      · simpa using fwd i 1 (Or.inl rfl)
      · simpa using fwd i 4 (Or.inr rfl)
      · rw [rev]
        simpa using fwd j 1 (Or.inl rfl)
      · rw [rev]
        simpa using fwd j 4 (Or.inr rfl)
  · rintro ⟨a, ha, hp⟩
    refine ⟨fun i => a (i.val : ZMod n), ?_, ?_⟩
    · intro i j e
      have v : (i.val : ZMod n).val = (j.val : ZMod n).val :=
        congrArg ZMod.val (ha e)
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt i.isLt,
          Nat.mod_eq_of_lt j.isLt] at v
      exact Fin.ext v
    · intro i s hs
      change Nat.Prime (a (((i.val+s)%n:ℕ) : ZMod n) - a (i.val : ZMod n)).natAbs
      have e : (((i.val+s)%n:ℕ) : ZMod n) = (i.val : ZMod n)+(s:ZMod n) := by
        apply ZMod.val_injective n
        rw [ZMod.val_natCast, Nat.mod_mod, ZMod.val_add, ZMod.val_natCast,
            ZMod.val_natCast, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt (show s<n by omega)]
      rw [e]
      apply hp
      rcases hs with rfl|rfl <;> simp

/-- Conjecture 18 of Laison, Starr and Walker, the full n ≥ 10, k = 4 branch. -/
theorem prime_distance_four (n : ℕ) (hn : 10 ≤ n) :
    ∃ a : ZMod n → ℤ, Function.Injective a ∧
      ∀ i j : ZMod n, (j=i+1 ∨ j=i+4 ∨ i=j+1 ∨ i=j+4) →
        Nat.Prime (a j - a i).natAbs :=
  (graph_iff n hn).mp (all_sizes n hn)

end DistanceFour

