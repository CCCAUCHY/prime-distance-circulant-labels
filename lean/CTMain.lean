import CTTransfer
import CTPair
import CTTriple

namespace ColumnTransfer

-- One entrance is needed for each parity in this use of transfer.
theorem family (r t : ℕ) (hr : 2 ≤ r) (ht : 2 ≤ t) :
    PD ((2*t+1)*r) (t*r) := by
  by_cases even : r%2=0
  · have e : r=2+2*((r-2)/2) := by omega
    rw [e]
    exact transfer _ t 2 _ (by omega) (by omega) (by decide) (two t ht)
  · have e : r=3+2*((r-3)/2) := by omega
    rw [e]
    exact transfer _ t 3 _ (by omega) (by omega) (by decide) (three t ht)

-- This iff describes the covered parameter set. It places no necessary
-- arithmetic restriction on other prime-distance graphs.
theorem parameters (n k : ℕ) :
    (2 ≤ n-2*k ∧ (n-2*k) ∣ k ∧ 2 ≤ k/(n-2*k)) ↔
    ∃ r t : ℕ, 2 ≤ r ∧ 2 ≤ t ∧ n=(2*t+1)*r ∧ k=t*r := by
  constructor
  · rintro ⟨hd,dv,q⟩
    have eq := Nat.div_mul_cancel dv
    refine ⟨n-2*k,k/(n-2*k),hd,q,?_,eq.symm⟩
    rw [Nat.add_mul,one_mul,Nat.mul_assoc,eq]
    omega
  · rintro ⟨r,t,hr,ht,rfl,rfl⟩
    have ed : (2*t+1)*r-2*(t*r)=r := by
      rw [Nat.add_mul,one_mul,Nat.mul_assoc]
      omega
    rw [ed,Nat.mul_div_cancel t (show 0<r by omega)]
    exact ⟨hr,⟨t,Nat.mul_comm t r⟩,ht⟩

theorem by_divisibility (n k : ℕ) (hd : 2 ≤ n-2*k)
    (dv : (n-2*k) ∣ k) (q : 2 ≤ k/(n-2*k)) : PD n k := by
  obtain ⟨r,t,hr,ht,en,ek⟩ := (parameters n k).mp ⟨hd,dv,q⟩
  rw [en,ek]
  exact family r t hr ht

end ColumnTransfer

#print ColumnTransfer.PD
#check ColumnTransfer.family
#check ColumnTransfer.parameters
#check ColumnTransfer.by_divisibility
#print axioms ColumnTransfer.family
#print axioms ColumnTransfer.parameters
#print axioms ColumnTransfer.by_divisibility
