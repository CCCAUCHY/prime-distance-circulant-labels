import LSWTransport
import OOResult
import DEResult
import Proof.Circulant
import Six
import OddUpper

namespace LSW18
open ColumnTransfer OddHeight

variable {n k b a d : ℕ}

theorem four (n : ℕ) (hn : 10≤n) : PD n 4 := by
  obtain ⟨f,inj,edges⟩ := DistanceFour.prime_distance_four n hn
  refine ⟨f,inj,?_⟩
  rintro i s (rfl|rfl)
  · exact edges i _ (.inl (by rw [Nat.cast_one]))
  · exact edges i _ (.inr (.inl (by simp)))

theorem six (n : ℕ) (hn : 14≤n) : PD n 6 := by
  obtain ⟨f,inj,edges⟩ := Six.prime_distance_six n hn
  exact ⟨f,inj,fun i s hs => (edges i s hs).1⟩

theorem gap_three (hd : 4≤d) : PD (2*d+3) d := by
  obtain ⟨f,inj,edges⟩ := TwoThree.upper d hd
  exact ⟨f,inj,fun i s hs => (edges i s hs).1⟩

/-- Exclude b = 1, b = 2 and n = 2b + 1 separately. -/
theorem inverse_range (onum : n%2=1) (lo : 4≤k) (size : 2*k+3≤n)
    (pos : 1≤b) (le : b*2≤n) (inv : Sign n (b*k) 1) :
    3≤b ∧ 2*b+3≤n := by
  have not1 : b≠1 := by
    intro h
    rw [h,Nat.one_mul] at inv
    have := inv.below (by omega) (by omega)
    omega
  have not2 : b≠2 := by
    intro h
    rw [h] at inv
    have := inv.below (by omega) (by omega)
    omega
  have notHalf : n≠2*b+1 := by
    intro e
    have h : b*k*2+k ≡ 0 [MOD n] := by
      rw [Nat.mul_right_comm, Nat.mul_comm b 2, ← Nat.succ_mul, Nat.succ_eq_add_one, ← e]
      exact (dvd_mul_right n k).modEq_zero_nat
    have q := (inv.mult 2).flip h
    rw [Nat.one_mul] at q
    have := q.below (by omega) (by omega)
    omega
  omega

theorem ordered_even (gt : WideForms) (onum : n%2=1)
    (ea : a%2=0) (ed : d%2=0) (lo : 4≤a) (ord : a≤d) (size : 2*d+3≤n)
    (inv : Sign n (a*d) 1) : PD n a := by
  by_cases h4 : a=4
  · subst a
    exact four n (by omega)
  by_cases h6 : a=6
  · subst a
    exact six n (by omega)
  by_cases near : n=2*d+3
  · have v : Sign n (d*a) 1 := by rw [Nat.mul_comm d a]; exact inv
    apply pull v
    rw [near]
    exact gap_three (by omega)
  exact DoubleEven.double_even gt onum ea ed (by omega) ord (by omega) inv

theorem coprime_even (gt : WideForms) (n k : ℕ) (onum : n%2=1)
    (ek : k%2=0) (lo : 4≤k) (size : 2*k+3≤n) (cop : n.gcd k=1) :
    PD n k := by
  have c : k.Coprime n := Nat.Coprime.symm (show n.Coprime k from cop)
  obtain ⟨b,_,pos,_,le,inv⟩ := OddHeight.inverse (by omega : 1<n) c
  obtain ⟨hb,eb⟩ := inverse_range onum lo size pos le inv
  by_cases ob : b%2=1
  · exact pull inv (OddOdd.raw gt n b onum ob hb eb)
  by_cases ord : b≤k
  · exact pull inv (ordered_even gt onum (by omega) ek (by omega) ord size inv)
  have sw : Sign n (k*b) 1 := by rw [Nat.mul_comm k b]; exact inv
  exact ordered_even gt onum ek (by omega) lo (by omega) eb sw

end LSW18
