import OOGreedy
import OHSystem

namespace OddOdd
open OddHeight OddHeight.Strip EvenPair ColumnTransfer
set_option maxHeartbeats 4500000

variable {a d u v w i j o p l : ℕ}

inductive Terms (a d : ℕ) : Form → Prop where
  | ext {r b i o z c j p s t : ℕ}
      (P : Part a d r b i o) (Q : Part a d z c j p)
      (arc : Arc (A a) s t) (no : r+s=z) (layer : c=(b+t)%2)
      (e : Link a d i j (16+p-o) t) :
      Terms a d (canonical (i/2) (j/2) o p)

lemma projEdge {z k : ℕ} (e : Link a d i j z k) : Edge a d (i/2) (j/2) z k :=
  ⟨i,j,e,rfl,rfl⟩

theorem sizes (fr : Guard a d) : WideWell (a+d) (Terms a d) := by
  intro f h
  cases h with
  | ext P Q _ _ _ e =>
    have := P.bounds fr.frame
    have := Q.bounds fr.frame
    have := (projEdge e).range fr
    dsimp only [canonical]
    omega

theorem supports (fr : Guard a d) : Simple (Terms a d) := by
  intro f g hf hg eq
  cases hf with
  | ext P Q _ _ _ e =>
    cases hg with
    | ext R S _ _ _ h =>
      dsimp only [canonical] at eq ⊢
      have := P.bounds fr.frame
      have := R.bounds fr.frame
      have z := (projEdge e).support fr (projEdge h) (by omega)
      congr 1 <;> omega

theorem plain (a d : ℕ) : Matching (Terms a d) := by
  intro f g hf _ hf1
  cases hf
  cases hf1

lemma descend2 (odd : a%2=1) (i o : ℕ) :
    (shade2 a d (2*(i/2))+o)%2=(shade2 a d i+o)%2 := by
  unfold shade2
  split_ifs <;> omega

lemma descend3 (i : ℕ) : shade3 a d u v (2*(i/2))=shade3 a d u v i := by
  unfold shade3
  rw [show 2*(i/2)/2=i/2 by omega]
  split_ifs <;> first | rfl | omega

theorem localTerms (fr : Guard a d) (hit : Witness a d u v w) : Local (Terms a d) := by
  intro l hl
  have base : ¬ l ∣ 1 := hl.not_dvd_one
  by_cases h2 : l=2
  · subst l
    refine ⟨1,fun i => shade2 a d (2*i),base,?_⟩
    intro f hf
    cases hf with
    | ext P Q arc no layer _ =>
      apply avoids
      unfold Nat.ModEq
      rw [descend2 fr.oa,descend2 fr.oa]
      exact avoids2 fr.frame P Q arc no layer
  by_cases h3 : l=3
  · subst l
    refine ⟨1,fun i => shade3 a d u v (2*i),base,?_⟩
    intro f hf
    cases hf with
    | ext P Q arc no _ _ =>
      apply avoids
      rw [descend3,descend3]
      exact avoids3 fr.frame hit P Q arc no
  have h4 : l≠4 := by intro e; subst l; exact (by decide : ¬ Nat.Prime 4) hl
  obtain ⟨x,col⟩ := OddOdd.greedy fr (show 5≤l by have := hl.two_le; omega) (a+d)
  refine ⟨1,x,base,?_⟩
  intro f hf
  cases hf with
  | @ext r b i o z c j p s t P Q arc no layer e =>
    apply avoids
    intro eq
    have hP := P.bounds fr.frame
    have hQ := Q.bounds fr.frame
    apply col (i/2) (j/2) _ _ (projEdge e) (by omega) (by omega)
    apply Nat.ModEq.add_right_cancel' o
    rw [show x (j/2)+(16+p-o)+o=x (j/2)+p+16 by omega,
      show x (i/2)+16+o=x (i/2)+o+16 by omega]
    exact eq.add_right 16

end OddOdd
#print axioms OddOdd.supports
#print axioms OddOdd.localTerms
