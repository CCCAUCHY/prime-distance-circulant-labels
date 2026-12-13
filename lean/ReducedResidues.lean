import ReducedArithmetic
import DVMain
import CTMain
import SLMain
import OSPublished
import ESPublished
import ESInitial

namespace ReducedResidues
open ColumnTransfer

-- One explicit statement for both slope families.
def DHL50 : Prop :=
  ∀ a : List ℕ, a.length=50 → a.Pairwise (· < ·) →
    (∀ p : ℕ, Nat.Prime p → ∃ b < p, ∀ i ∈ a, i%p ≠ b) →
    Set.Infinite {n : ℕ | ∃ i ∈ a, ∃ j ∈ a, i<j ∧ (n+i).Prime ∧ (n+j).Prime}

theorem same_odd : DHL50 = OddSlope.DHL50InfinitelyOften := rfl
theorem same_even : DHL50 = EvenSlope.DHL50InfinitelyOften := rfl

theorem necessary (n k : ℕ) (a : PD n k) : (n,k) ≠ (6,2) := by
  intro e
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  exact DivisiblePD.NoSix.no_six a

-- t=1 invokes the exact divisibility classification. For larger t
-- it suffices to supply the positive direction at width gcd(n,k).
theorem assemble (n k : ℕ) (hk : 2 ≤ k) (hn : 2*k ≤ n) (hg : 2 ≤ n.gcd k)
    (pos : 2 ≤ k/(n.gcd k) → 2*(k/(n.gcd k)) ≤ n/(n.gcd k) →
      PD ((n/(n.gcd k))*(n.gcd k)) ((k/(n.gcd k))*(n.gcd k))) :
    PD n k ↔ (n,k) ≠ (6,2) := by
  obtain ⟨en,ek,ht,hh,_⟩ := decompose n k hk hn hg
  by_cases one : k/(n.gcd k)=1
  · rw [one,Nat.one_mul] at ek
    have dv : k ∣ n := by
      have d := Nat.gcd_dvd_left n k
      rw [← ek] at d
      exact d
    exact DivisiblePD.by_divisibility n k hk hn dv
  · have lo : 2 ≤ k/(n.gcd k) := Nat.lt_of_le_of_ne ht (Ne.symm one)
    have a := pos lo hh
    rw [← en,← ek] at a
    exact ⟨necessary n k,fun _ => a⟩

theorem produce (h t g : ℕ) (ht : 2 ≤ t) (hg : 2 ≤ g) (hh : 2*t ≤ h)
    (d : Cong h t)
    (odd : ∀ q, 1 ≤ q → OddSlope.Target q t h → PD (h*g) (t*g))
    (even : ∀ q, 2 ≤ q → EvenSlope.Target q t h → PD (h*g) (t*g)) :
    PD (h*g) (t*g) := by
  rcases routes ht hh d with first|⟨q,hq,e⟩|⟨q,hq,e⟩
  · rw [first]
    exact ColumnTransfer.family g t hg ht
  · exact odd q hq e
  · exact even q hq e

theorem classification (external : DHL50) (n k : ℕ)
    (hk : 2 ≤ k) (hn : 2*k ≤ n) (hg : 2 ≤ n.gcd k)
    (d : k/(n.gcd k) ∣ (n/(n.gcd k)-1) ∨ k/(n.gcd k) ∣ (n/(n.gcd k)+1)) :
    PD n k ↔ (n,k) ≠ (6,2) := by
  apply assemble n k hk hn hg
  intro ht hh
  exact produce _ _ _ ht hg hh d
    (fun q hq => OddSlope.family (OddSlope.specialize_DHL external) q _ _ _ hq ht hg)
    (fun q hq => EvenSlope.family (EvenSlope.specialize_DHL external) q _ _ _ hq ht hg)

theorem million (n k : ℕ)
    (hk : 2 ≤ k) (hn : 2*k ≤ n) (hg : 2 ≤ n.gcd k)
    (d : k/(n.gcd k) ∣ (n/(n.gcd k)-1) ∨ k/(n.gcd k) ∣ (n/(n.gcd k)+1))
    (cap : k/(n.gcd k) ≤ 1000000) :
    PD n k ↔ (n,k) ≠ (6,2) := by
  apply assemble n k hk hn hg
  intro ht hh
  exact produce _ _ _ ht hg hh d
    (fun q hq => OddSlope.million q _ _ _ hq ht cap hg)
    (fun q hq => EvenSlope.million q _ _ _ hq ht cap hg)

theorem near (n k : ℕ)
    (hk : 2 ≤ k) (hn : 2*k ≤ n) (hg : 2 ≤ n.gcd k)
    (d : Near (n/(n.gcd k)) (k/(n.gcd k))) :
    PD n k ↔ (n,k) ≠ (6,2) := by
  apply assemble n k hk hn hg
  intro ht _
  rcases d with first|three|four
  · rw [first]
    exact ColumnTransfer.family _ _ hg ht
  · exact ThreeSlopes.family _ _ _ ht hg three
  · exact EvenSlope.initial _ _ _ ht hg four

end ReducedResidues

#print ReducedResidues.DHL50
#check ReducedResidues.classification
#check ReducedResidues.million
#check ReducedResidues.near
#print axioms ReducedResidues.same_odd
#print axioms ReducedResidues.same_even
#print axioms ReducedResidues.classification
#print axioms ReducedResidues.million
#print axioms ReducedResidues.near
