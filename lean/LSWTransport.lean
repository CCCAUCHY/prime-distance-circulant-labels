import CTGrid

namespace LSW18
open ColumnTransfer

/-- The excluded union, in the original natural-number parameters. -/
def Excluded (n k : ℕ) : Prop :=
  (n%2=1 ∧ k=2) ∨ (n%2=1 ∧ n=2*k+1) ∨ (n,k)=(6,2)

/-- One injection for all four directed increments, with no nonedge condition. -/
def Signed (n k : ℕ) : Prop :=
  ∃ f : ZMod n → ℤ, Function.Injective f ∧
    ∀ x s : ZMod n, s=1 ∨ s= -1 ∨ s=(k : ZMod n) ∨ s= -(k : ZMod n) →
      Nat.Prime (f (x+s)-f x).natAbs

variable {n k b : ℕ}

theorem signed_iff : Signed n k ↔ PD n k := by
  constructor
  · rintro ⟨f,hf,go⟩
    refine ⟨f,hf,?_⟩
    rintro x s (rfl|rfl)
    · rw [Nat.cast_one]
      exact go x _ (.inl rfl)
    · exact go x _ (.inr (.inr (.inl rfl)))
  · rintro ⟨f,hf,go⟩
    refine ⟨f,hf,?_⟩
    have rev (x : ZMod n) (s : ℕ) (hs : s=1 ∨ s=k) :
        Nat.Prime (f (x+ -(s:ZMod n))-f x).natAbs := by
      have p := go (x+ -(s:ZMod n)) s hs
      rw [neg_add_cancel_right] at p
      rw [show f (x+ -(s:ZMod n))-f x= -(f x-f (x+ -(s:ZMod n))) by omega,
        Int.natAbs_neg]
      exact p
    rintro x s (rfl|rfl|rfl|rfl)
    · simpa only [Nat.cast_one] using go x 1 (.inl rfl)
    · simpa only [Nat.cast_one] using rev x 1 (.inl rfl)
    · exact go x k (.inr rfl)
    · exact rev x k (.inr rfl)

/-- Multiplication by b exchanges the two generators up to sign.
    The same equation proves injectivity, even when the sign is negative. -/
theorem pull (hb : b*k ≡ 1 [MOD n] ∨ b*k+1 ≡ 0 [MOD n])
    (old : PD n b) : PD n k := by
  have e : (b:ZMod n)*(k:ZMod n)=1 ∨ (b:ZMod n)*(k:ZMod n)= -1 := by
    rcases hb with h|h
    · left
      simpa only [Nat.cast_mul,Nat.cast_one] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr h
    · right
      apply eq_neg_of_add_eq_zero_left
      simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_zero] using
        (ZMod.natCast_eq_natCast_iff _ _ _).mpr h
  obtain ⟨f,hf,go⟩ := signed_iff.mpr old
  refine ⟨fun x => f ((b:ZMod n)*x),?_,?_⟩
  · intro x y eq
    have c := congrArg (fun z : ZMod n => (k:ZMod n)*z) (hf eq)
    change (k:ZMod n)*((b:ZMod n)*x)=(k:ZMod n)*((b:ZMod n)*y) at c
    rw [← mul_assoc,← mul_assoc,mul_comm (k:ZMod n) (b:ZMod n)] at c
    rcases e with e|e <;> simpa only [e,one_mul,neg_one_mul,neg_inj] using c
  · intro x s hs
    dsimp
    rw [mul_add]
    apply go
    rcases hs with rfl|rfl
    · exact .inr (.inr (.inl (by rw [Nat.cast_one,mul_one])))
    · exact e.imp_right (fun h => .inl h)

end LSW18
