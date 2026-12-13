import OHInput
import OHRoute
import OHGreedy
import OHColors

namespace OddHeight
open Strip EvenPair ColumnTransfer
set_option maxHeartbeats 1500000
variable {a d u v w i j o p l : ℕ}

def canonical (i j o p : ℕ) : Form := ⟨j,i,p-o,o-p,0⟩

inductive Conditions (a d : ℕ) : Form → Prop where
  | ext {r b i o z c j p s t : ℕ}
      (P : Part a d r b i o) (Q : Part a d z c j p)
      (arc : Arc (A a) s t) (no : r+s=z) (layer : c=(b+t)%2)
      (e : Link a d i j (16+p-o) t) :
      Conditions a d (canonical i j o p)

theorem sizes (fr : Frame a d) : WideWell (2*(a+d)) (Conditions a d) := by
  intro f h
  cases h with
  | ext P Q _ _ _ e =>
    have := P.bounds fr
    have := Q.bounds fr
    have := e.range fr
    dsimp only [canonical]
    omega

theorem supports (fr : Frame a d) : Simple (Conditions a d) := by
  intro f g hf hg eq
  cases hf with
  | ext P Q _ _ _ e =>
    cases hg with
    | ext R S _ _ _ h =>
      dsimp only [canonical] at eq ⊢
      have := P.bounds fr
      have := R.bounds fr
      have z := e.support fr h (by omega)
      congr 1 <;> omega

theorem plain (a d : ℕ) : Matching (Conditions a d) := by
  intro f g hf _ hf1
  cases hf
  cases hf1

lemma canonical_value (i j o p q : ℕ) (x : ℕ → ℕ) :
    (canonical i j o p).value q x = (((x j+p:ℕ):ℤ)-↑(x i+o)).natAbs := by
  unfold Form.value
  dsimp only [canonical]
  rw [Nat.zero_mul]
  congr 1
  omega

lemma avoids (q : ℕ) (x : ℕ → ℕ) (hne : ¬ x j+p ≡ x i+o [MOD l]) :
    ¬ l ∣ (canonical i j o p).value q x := by
  rw [canonical_value]
  intro h
  apply hne
  apply Nat.ModEq.symm
  rw [Nat.modEq_iff_dvd]
  apply Int.natAbs_dvd_natAbs.mp
  simpa using h

theorem admissible (fr : Frame a d) (hit : Witness a d u v w) : Local (Conditions a d) := by
  intro l hl
  have base : ¬ l ∣ 1 := hl.not_dvd_one
  by_cases h2 : l=2
  · subst l
    refine ⟨1,shade2 a d,base,?_⟩
    intro f hf
    cases hf with
    | ext P Q arc no layer _ => exact avoids 1 _ (avoids2 fr P Q arc no layer)
  by_cases h3 : l=3
  · subst l
    refine ⟨1,shade3 a d u v,base,?_⟩
    intro f hf
    cases hf with
    | ext P Q arc no _ _ => exact avoids 1 _ (avoids3 fr hit P Q arc no)
  have h4 : l≠4 := by intro e; subst l; exact (by decide : ¬ Nat.Prime 4) hl
  obtain ⟨x,col⟩ := greedy fr (show 5≤l by have := hl.two_le;omega) (2*(a+d))
  refine ⟨1,x,base,?_⟩
  intro f hf
  cases hf with
  | @ext r b i o z c j p s t P Q arc no layer e =>
    apply avoids
    intro eq
    have A := P.bounds fr
    have B := Q.bounds fr
    apply col i j _ _ e A.2.2.1 B.2.2.1
    apply Nat.ModEq.add_right_cancel' o
    rw [show x j+(16+p-o)+o=x j+p+16 by omega,
      show x i+16+o=x i+o+16 by omega]
    exact eq.add_right 16

end OddHeight
#print axioms OddHeight.sizes
#print axioms OddHeight.supports
#print axioms OddHeight.plain
#print axioms OddHeight.admissible
