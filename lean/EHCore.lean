import ReducedArithmetic
import DVPositive
import TCFree

namespace EvenHeight
open ColumnTransfer

lemma reduced {h t g : ℕ} (hg : 2≤g) (ht : 1≤t) (hh : 2*t≤h)
    (eh : h%2=0) (gg : (h*g).gcd (t*g)=g) :
    t%2=1 ∧ (t=1 ∨ (3≤t ∧ 2*t<h)) := by
  rw [Nat.gcd_mul_right] at gg
  have cop : h.gcd t = 1 :=
    Nat.mul_right_cancel (by omega : 0<g) (by rw [gg,Nat.one_mul])
  have only (d : ℕ) (a : d∣h) (b : d∣t) : d=1 := by
    have f := Nat.dvd_gcd a b
    rw [cop] at f
    exact Nat.dvd_one.mp f
  have odd : t%2=1 := by
    by_contra e
    have r := only 2 (Nat.dvd_of_mod_eq_zero eh) (Nat.dvd_of_mod_eq_zero (by omega))
    omega
  refine ⟨odd,?_⟩
  by_cases one : t=1
  · exact Or.inl one
  right
  refine ⟨by omega,?_⟩
  apply Nat.lt_of_le_of_ne hh
  intro f
  exact one (only t (by rw [← f]; exact Nat.dvd_mul_left _ _) (dvd_refl _))

-- These branches do not use the analytic input.
theorem elementary {h t g : ℕ} (hg : 2≤g) (ht : 1≤t) (hh : 2*t≤h)
    (eh : h%2=0) (ot : t%2=1) (case0 : t=1 ∨ g%2=1) :
    PD (h*g) (t*g) := by
  rcases case0 with one|og
  · rw [one,Nat.one_mul]
    exact DivisiblePD.positive h g (by omega) hg (by simp only [Ne,Prod.mk.injEq]; omega)
  · have en : (h*g)%2=0 := by rw [Nat.mul_mod,eh]; omega
    have ok : (t*g)%2=1 := by rw [Nat.mul_mod,ot,og]
    have size : 2*(t*g)≤h*g := by
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ hh
    obtain ⟨_,w,r⟩ := ThreeEntry.Elementary.entry
      (show 2≤t*g from hg.trans (Nat.le_mul_of_pos_left _ ht)) size en ok
    exact DivisiblePD.of_ok r.width r.size (w:=w) ⟨r.inj,r.edges⟩

theorem assemble (n k : ℕ) (hk : 2≤k) (hn : 2*k≤n) (hg : 2≤n.gcd k)
    (eh : (n/n.gcd k)%2=0)
    (pairs : ∀ h t g : ℕ, 3≤t → t%2=1 → h%2=0 → 2*t<h → 2≤g → g%2=0 →
      PD (h*g) (t*g)) :
    PD n k := by
  obtain ⟨en,ek,ht,hh,_⟩ := ReducedResidues.decompose n k hk hn hg
  have gg : ((n/n.gcd k)*n.gcd k).gcd ((k/n.gcd k)*n.gcd k)=n.gcd k := by
    rw [← en,← ek]
  obtain ⟨ot,alt⟩ := reduced hg ht hh eh gg
  have answer : PD ((n/n.gcd k)*n.gcd k) ((k/n.gcd k)*n.gcd k) := by
    by_cases base : k/n.gcd k=1 ∨ (n.gcd k)%2=1
    · exact elementary hg ht hh eh ot base
    exact pairs _ _ _ (by omega) ot eh (by omega) hg (by omega)
  rw [← en,← ek] at answer
  exact answer

end EvenHeight

#print axioms EvenHeight.reduced
#print axioms EvenHeight.elementary
#print axioms EvenHeight.assemble
