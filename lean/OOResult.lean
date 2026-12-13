import OOMain
import OOReduce

namespace OddOdd
open OddHeight ColumnTransfer

theorem raw (gt : WideForms) (n k : ℕ) (onum : n%2=1) (ok : k%2=1)
    (hk : 3≤k) (size : 2*k+3≤n) : PD n k := by
  by_cases small : k=3
  · subst k
    exact three onum (by omega)
  have ha : 5≤k := by omega
  let d := n-2*k
  have e : n=2*k+d := by unfold d; omega
  have od : d%2=1 := by omega
  by_cases gap : d=3
  · exact gapThree onum ha (by omega)
  have hd : 5≤d := by omega
  by_cases mid : d=k
  · rw [show n=3*k by omega]
    exact DivisiblePD.positive 3 k (by decide) (by omega) (by intro h; cases h; omega)
  by_cases near : d+2=k ∨ k+2=d
  · exact lineThree onum ha (by omega)
  by_cases four : d+1=2*k ∨ d=2*k+1
  · exact lineFour onum ha (by omega)
  by_cases five : k+1=2*d ∨ k=2*d+1
  · exact lineFive onum ha (by omega) (by omega)
  have fr : Guard k d := ⟨ha,hd,ok,od,by omega,by omega,by omega⟩
  rw [e]
  exact OddOdd.blocks gt fr

/-- Both directions in the original cyclic coordinates, using the same labelling. -/
theorem signed (gt : WideForms) (n k : ℕ) (onum : n%2=1) (ok : k%2=1)
    (hk : 3≤k) (size : 2*k+3≤n) :
    ∃ f : ZMod n → ℤ, Function.Injective f ∧
      ∀ x : ZMod n, ∀ s : ℕ, s=1 ∨ s=k →
        Nat.Prime (f (x+(s:ZMod n)) - f x).natAbs ∧
        Nat.Prime (f (x-(s:ZMod n)) - f x).natAbs := by
  obtain ⟨f,inj,edges⟩ := raw gt n k onum ok hk size
  refine ⟨f,inj,fun x s hs => ⟨edges x s hs,?_⟩⟩
  have e := edges (x-(s:ZMod n)) s hs
  rw [sub_add_cancel] at e
  rw [← Int.natAbs_neg,neg_sub]
  exact e

end OddOdd
#check OddOdd.raw
#check OddOdd.signed
#print axioms OddOdd.raw
#print axioms OddOdd.signed
