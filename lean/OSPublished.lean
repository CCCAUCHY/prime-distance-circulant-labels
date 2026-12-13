import OSMain
import Mathlib.Data.Set.Finite.Basic

namespace OddSlope
open ColumnTransfer

-- The natural-offset instance of Polymath's DHL[50,2].
def DHL50InfinitelyOften : Prop :=
  ∀ a : List ℕ, a.length=50 → a.Pairwise (· < ·) →
    (∀ p : ℕ, Nat.Prime p → ∃ b < p, ∀ i ∈ a, i%p ≠ b) →
    Set.Infinite {n : ℕ | ∃ i ∈ a, ∃ j ∈ a, i<j ∧ (n+i).Prime ∧ (n+j).Prime}

theorem large_modulus (a : List ℕ) (p : ℕ) (h : a.length<p) :
    ∃ b < p, ∀ i ∈ a, i%p ≠ b := by
  by_contra! bad
  have sub : Finset.range p ⊆ (a.map (· % p)).toFinset := by
    intro b hb
    obtain ⟨i,hi,e⟩ := bad b (Finset.mem_range.mp hb)
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨i,hi,e⟩)
  have s := (Finset.card_le_card sub).trans (List.toFinset_card_le _)
  rw [Finset.card_range,List.length_map] at s
  omega

theorem specialize_DHL (external : DHL50InfinitelyOften) : DHL50 := by
  intro a len ord ad L
  have adm : ∀ p : ℕ, Nat.Prime p → ∃ b < p, ∀ i ∈ a, i%p ≠ b := by
    intro p hp
    by_cases hi : p ≤ 50
    · obtain ⟨b,hb⟩ := ad ⟨p,by omega⟩ hp
      exact ⟨b.val,b.isLt,hb⟩
    · exact large_modulus a p (by omega)
  obtain ⟨n,⟨i,hi,j,hj,e,p,q⟩,hn⟩ :=
    (external a len ord adm).exists_notMem_finset (Finset.range (L+1))
  rw [Finset.mem_range] at hn
  exact ⟨n,i,j,by omega,hi,hj,e,p,q⟩

theorem odd_slope (external : DHL50InfinitelyOften) (q t r h ε : ℤ)
    (hq : 1 ≤ q) (ht : 2 ≤ t) (hr : 2 ≤ r)
    (sign : ε = -1 ∨ ε = 1) (line : h=(2*q+1)*t+ε) :
    ∃ a : ZMod (h*r).toNat → ℤ, Function.Injective a ∧
      ∀ x : ZMod (h*r).toNat, ∀ s : ℤ, s=1 ∨ s=t*r →
        Nat.Prime (a (x+(s:ZMod (h*r).toNat)) - a x).natAbs :=
  integer_parameters (specialize_DHL external) q t r h ε hq ht hr sign line

end OddSlope
#print OddSlope.DHL50InfinitelyOften
#check OddSlope.odd_slope
#print axioms OddSlope.large_modulus
#print axioms OddSlope.specialize_DHL
#print axioms OddSlope.odd_slope
