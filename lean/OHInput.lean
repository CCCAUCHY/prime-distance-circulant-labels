import EPSystem

namespace OddHeight
open EvenPair

def WideWell (L : ℕ) (E : Form → Prop) : Prop :=
  ∀ e, E e → e.a<L ∧ e.b<L ∧ e.a≠e.b ∧ e.u≤16 ∧ e.v≤16 ∧ e.z≤1

/- Graph-independent analytic input, justified in the paper, not an added
   postulate. The extra prime p is needed only to specialize to older routes. -/
def WideForms : Prop :=
  ∀ (L : ℕ) (E : Form → Prop), WideWell L E → Simple E → Matching E → Local E →
    ∃ p : ℕ, ∃ x : ℕ → ℕ, p.Prime ∧
      (∀ i j, i<j → j<L → x i+16<x j) ∧
      (∀ i, i<L → x i+16<p) ∧
      ∀ e, E e → (e.value p x).Prime

theorem narrow (gt : WideForms) : SimpleForms := by
  intro L E well simpE matching localE
  have h : WideWell L E := by
    intro e he
    obtain ⟨i,j,ne,u,v,z⟩ := well e he
    exact ⟨i,j,ne,by omega,by omega,z⟩
  obtain ⟨p,x,hp,sep,bound,tests⟩ := gt L E h simpE matching localE
  exact ⟨p,x,hp,fun i j a b => by have := sep i j a b; omega,
    fun i a => by have := bound i a; omega,tests⟩

end OddHeight
#print OddHeight.WideForms
#print axioms OddHeight.narrow
