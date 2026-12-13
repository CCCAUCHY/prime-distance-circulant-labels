import EHFloor
import EPSystem

namespace EvenHeight
open ColumnTransfer EvenPair
variable {L t : ℕ}

-- Exactly the two types of ordinary edges. No marked forms.
inductive Rows (L t : ℕ) : Form → Prop where
  | short (i j : ℕ) (hi : i<L) (hj : j<L) (s : Jump L i j 1) :
      Rows L t ⟨j,i,0,2,0⟩
  | long (i j : ℕ) (hi : i<L) (hj : j<L) (s : Jump L i j t) :
      Rows L t ⟨j,i,0,0,0⟩

theorem supports (ht : 3≤t) (large : 2*t<L) :
    Well L (Rows L t) ∧ Simple (Rows L t) ∧ Matching (Rows L t) := by
  refine ⟨?_,?_,?_⟩
  · intro e h
    cases h <;> simp [Jump] at * <;> omega
  · intro e f h k eq
    cases h <;> cases k <;> simp [Jump] at * <;> omega
  · intro e f h _ z
    cases h <;> contradiction

lemma three (ht : 3≤t) (odd : t%2=1) (even : L%2=0) (large : 2*t<L)
    (e : Form) (he : Rows L t e) : ¬ 3 ∣ e.value 1 (shade L (scale L t)) := by
  obtain ⟨_,ha,lo,hi⟩ := scale_ok ht odd even large
  have multiple : 3 ∣ scale L t := Nat.dvd_mul_right _ _
  cases he with
  | short i j _ _ s =>
    obtain ⟨c,hc,h1,h2⟩ := cyclic_carry (a:=scale L t) (b:=0) (by omega)
      (by rw [Nat.mul_zero]; omega) (by rw [Nat.mul_one,Nat.mul_zero]; omega) s
    simp only [Form.value,Nat.zero_mul,Nat.zero_add,Nat.add_zero]
    omega
  | long i j _ _ s =>
    obtain ⟨c,hc,h1,h2⟩ := cyclic_carry (a:=scale L t) (b:=1) (by omega)
      (by rw [Nat.mul_one]; omega) (by rw [Nat.mul_one]; omega) s
    simp only [Form.value,Nat.zero_mul,Nat.zero_add,Nat.add_zero]
    omega

theorem admissible (ht : 3≤t) (odd : t%2=1) (even : L%2=0) (large : 2*t<L) :
    Local (Rows L t) := by
  intro l hl
  have lb := hl.two_le
  have h1 : ¬ l ∣ 1 := by rw [Nat.dvd_one]; omega
  by_cases eq : l=3
  · subst l
    exact ⟨1,shade L (scale L t),h1,three ht odd even large⟩
  refine ⟨1,fun i => i%2,h1,?_⟩
  intro e he
  have v : e.value 1 (fun i => i%2)=1 ∨ e.value 1 (fun i => i%2)=3 := by
    cases he <;> simp only [Form.value,Jump] at * <;> omega
  rcases v with a|a
  · rw [a]
    exact h1
  · rw [a]
    exact fun d => eq ((Nat.prime_dvd_prime_iff_eq hl (by decide : Nat.Prime 3)).mp d)

end EvenHeight

#print axioms EvenHeight.supports
#print axioms EvenHeight.admissible
