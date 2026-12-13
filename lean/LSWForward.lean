import LSWCoprime
import LSWReduced
import OOClass

namespace LSW18
open ColumnTransfer

/-- All allowed parameters, with the two published inputs as explicit arguments. -/
theorem forward (gt : OddHeight.WideForms) (dhl : ReducedResidues.DHL50)
    (n k : ℕ) (hk : 2≤k) (hn : 2*k≤n) (good : ¬Excluded n k) : PD n k := by
  by_cases en : n%2=0
  · exact (EvenOrder.classification gt n k hk hn en).mpr
      (fun e => good (.inr (.inr e)))
  have onum : n%2=1 := by omega
  have k2 : k≠2 := fun e => good (.inl ⟨onum,e⟩)
  have far : n≠2*k+1 := fun e => good (.inr (.inl ⟨onum,e⟩))
  have size : 2*k+3≤n := by omega
  by_cases ok : k%2=1
  · exact OddOdd.raw gt n k onum ok (by omega) size
  by_cases cop : n.gcd k=1
  · exact coprime_even gt n k onum (by omega) (by omega) size cop
  have nz : n.gcd k≠0 := by
    intro e
    have h := Nat.gcd_dvd_right n k
    rw [e,zero_dvd_iff] at h
    omega
  exact noncoprime_even gt dhl n k hk hn onum (by omega) (by omega)

theorem forward_signed (gt : OddHeight.WideForms) (dhl : ReducedResidues.DHL50)
    (n k : ℕ) (hk : 2≤k) (hn : 2*k≤n)
    (good : ¬((n%2=1 ∧ k=2) ∨ (n%2=1 ∧ n=2*k+1) ∨ (n,k)=(6,2))) :
    ∃ f : ZMod n → ℤ, Function.Injective f ∧
      ∀ x s : ZMod n, s=1 ∨ s= -1 ∨ s=(k : ZMod n) ∨ s= -(k : ZMod n) →
        Nat.Prime (f (x+s)-f x).natAbs :=
  signed_iff.mpr (forward gt dhl n k hk hn good)

end LSW18
