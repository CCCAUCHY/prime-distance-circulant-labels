import EHCore
import EHPairs

namespace EvenHeight
open ColumnTransfer

theorem result (gt : EvenPair.SimpleForms) (n k : ℕ)
    (hk : 2≤k) (hn : 2*k≤n) (hg : 2≤n.gcd k)
    (eh : (n/n.gcd k)%2=0) : PD n k :=
  assemble n k hk hn hg eh
    (fun _ _ _ ht odd even large g2 ge => even_width gt ht odd even large g2 ge)

-- The same injection certifies both directions of each cyclic edge.
theorem signed_of_pd {n k : ℕ} (P : PD n k) :
    ∃ a : ZMod n → ℤ, Function.Injective a ∧
      ∀ x : ZMod n, ∀ s : ℤ, s=1 ∨ s= -1 ∨ s=(k:ℤ) ∨ s= -(k:ℤ) →
        Nat.Prime (a (x+(s:ZMod n))-a x).natAbs := by
  obtain ⟨a,inj,e⟩ := P
  have back (x : ZMod n) (i : ℕ) (hi : i=1 ∨ i=k) :
      Nat.Prime (a (x-(i:ZMod n))-a x).natAbs := by
    have z := e (x-(i:ZMod n)) i hi
    rw [sub_add_cancel] at z
    rw [show (a (x-(i:ZMod n))-a x).natAbs = (a x-a (x-(i:ZMod n))).natAbs by omega]
    exact z
  refine ⟨a,inj,?_⟩
  intro x s hs
  rcases hs with rfl|rfl|rfl|rfl
  · simpa using e x 1 (Or.inl rfl)
  · simpa [sub_eq_add_neg] using back x 1 (Or.inl rfl)
  · simpa only [Int.cast_natCast] using e x k (Or.inr rfl)
  · simpa only [Int.cast_neg,Int.cast_natCast,sub_eq_add_neg] using back x k (Or.inr rfl)

theorem signed (gt : EvenPair.SimpleForms) (n k : ℕ)
    (hk : 2≤k) (hn : 2*k≤n) (hg : 2≤n.gcd k) (eh : (n/n.gcd k)%2=0) :
    ∃ a : ZMod n → ℤ, Function.Injective a ∧
      ∀ x : ZMod n, ∀ s : ℤ, s=1 ∨ s= -1 ∨ s=(k:ℤ) ∨ s= -(k:ℤ) →
        Nat.Prime (a (x+(s:ZMod n))-a x).natAbs :=
  signed_of_pd (result gt n k hk hn hg eh)

end EvenHeight
#check EvenHeight.result
#check EvenHeight.signed
#print axioms EvenHeight.result
#print axioms EvenHeight.signed_of_pd
#print axioms EvenHeight.signed
