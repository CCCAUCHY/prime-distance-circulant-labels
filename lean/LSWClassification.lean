import LSWForward
import LSWOddTwo

/- Full classification, including the independent reverse implication. -/
namespace LSW18
open ColumnTransfer

theorem classification (gt : OddHeight.WideForms) (dhl : ReducedResidues.DHL50)
    (n k : ℕ) (hk : 2≤k) (hn : 2*k≤n) : PD n k ↔ ¬Excluded n k :=
  ⟨necessary n k hk hn,forward gt dhl n k hk hn⟩

theorem raw (gt : OddHeight.WideForms) (dhl : ReducedResidues.DHL50)
    (n k : ℕ) (hk : 2≤k) (hn : 2*k≤n) :
    (∃ f : ZMod n → ℤ, Function.Injective f ∧
      ∀ x : ZMod n, ∀ s : ℕ, s=1 ∨ s=k → Nat.Prime (f (x+(s:ZMod n))-f x).natAbs) ↔
    ¬((n%2=1 ∧ k=2) ∨ (n%2=1 ∧ n=2*k+1) ∨ (n,k)=(6,2)) :=
  classification gt dhl n k hk hn

theorem signed (gt : OddHeight.WideForms) (dhl : ReducedResidues.DHL50)
    (n k : ℕ) (hk : 2≤k) (hn : 2*k≤n) :
    (∃ f : ZMod n → ℤ, Function.Injective f ∧
      ∀ x s : ZMod n, s=1 ∨ s= -1 ∨ s=(k : ZMod n) ∨ s= -(k : ZMod n) →
        Nat.Prime (f (x+s)-f x).natAbs) ↔
    ¬((n%2=1 ∧ k=2) ∨ (n%2=1 ∧ n=2*k+1) ∨ (n,k)=(6,2)) :=
  signed_iff.trans (classification gt dhl n k hk hn)

theorem author (gt : OddHeight.WideForms) (dhl : ReducedResidues.DHL50)
    (n k : ℕ) (hk : 2≤k) (hn : 2*k≤n) :
    (∃ f : ZMod n → ℤ, Function.Injective f ∧
      ∀ x s : ZMod n, s=1 ∨ s= -1 ∨ s=(k : ZMod n) ∨ s= -(k : ZMod n) →
        Nat.Prime (f (x+s)-f x).natAbs) ↔
    ¬((Odd n ∧ k=2) ∨ (Odd n ∧ k=(n-1)/2) ∨ (n,k)=(6,2)) := by
  have odd : Odd n ↔ n%2=1 := by
    constructor
    · rintro ⟨m,hm⟩
      omega
    · intro h
      exact ⟨n/2,by omega⟩
  have eq : (n%2=1 ∧ n=2*k+1) ↔ (n%2=1 ∧ k=(n-1)/2) := by omega
  rw [odd,← eq]
  exact signed gt dhl n k hk hn

end LSW18
