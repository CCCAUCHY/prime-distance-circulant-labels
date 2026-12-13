import CTGrid

namespace EvenPair
open ColumnTransfer

-- The linear part is x_a - x_b + z*p. Neither direction nor sign matters for natAbs.
structure Form where
  a : ℕ
  b : ℕ
  u : ℕ
  v : ℕ
  z : ℕ
  deriving DecidableEq

def Form.value (e : Form) (p : ℕ) (x : ℕ → ℕ) : ℕ :=
  (((e.z*p+x e.a+e.u:ℕ):ℤ)-↑(x e.b+e.v)).natAbs

def Well (L : ℕ) (E : Form → Prop) : Prop :=
  ∀ e, E e → e.a<L ∧ e.b<L ∧ e.a≠e.b ∧ e.u≤2 ∧ e.v≤2 ∧ e.z≤1

def Simple (E : Form → Prop) : Prop :=
  ∀ e f, E e → E f → (e.a=f.a ∧ e.b=f.b ∨ e.a=f.b ∧ e.b=f.a) → e=f

def Matching (E : Form → Prop) : Prop :=
  ∀ e f, E e → E f → e.z=1 → f.z=1 →
    e=f ∨ (e.a≠f.a ∧ e.a≠f.b ∧ e.b≠f.a ∧ e.b≠f.b)

def Local (E : Form → Prop) : Prop :=
  ∀ l : ℕ, l.Prime → ∃ p : ℕ, ∃ x : ℕ → ℕ, ¬ l ∣ p ∧ ∀ e, E e → ¬ l ∣ e.value p x

-- Published analytic input in a restricted, graph-independent form.
-- Not asserted as an axiom or proved by this file.
def SimpleForms : Prop :=
  ∀ (L : ℕ) (E : Form → Prop), Well L E → Simple E → Matching E → Local E →
    ∃ p : ℕ, ∃ x : ℕ → ℕ, p.Prime ∧
      (∀ i j, i<j → j<L → x i+2<x j) ∧
      (∀ i, i<L → x i+2<p) ∧
      ∀ e, E e → (e.value p x).Prime

abbrev Line (L t : ℕ) := L = 4*t-2 ∨ L = 4*t+2

inductive Clauses (L t : ℕ) : Form → Prop where
  | short (i j : ℕ) (hi : i<L) (hj : j<L) (step : Jump L i j 1) :
      Clauses L t ⟨j,i,0,2,0⟩
  | long (i j : ℕ) (hi : i<L) (hj : j<L) (step : Jump L i j t) :
      Clauses L t ⟨j,i,0,0,0⟩
  | left : Clauses L t ⟨0,t-1,0,2,1⟩
  | right : Clauses L t ⟨L-1,L-t,2,0,1⟩

variable {L t : ℕ}

lemma well (ht : 5≤t) (line : Line L t) : Well L (Clauses L t) := by
  unfold Line at line
  intro e he
  cases he <;> simp only [Jump] at * <;> omega

lemma simple (ht : 5≤t) (line : Line L t) : Simple (Clauses L t) := by
  unfold Line at line
  intro e f he hf h
  cases he <;> cases hf <;> simp [Jump] at * <;> omega

lemma matching (ht : 5≤t) (line : Line L t) : Matching (Clauses L t) := by
  unfold Line at line
  intro e f he hf h k
  cases he <;> cases hf <;> simp at * <;> omega

end EvenPair

#print axioms EvenPair.well
#print axioms EvenPair.simple
#print axioms EvenPair.matching
