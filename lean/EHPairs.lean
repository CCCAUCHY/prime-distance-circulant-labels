import EHForms
import DVCore
import CTTransfer

namespace EvenHeight
open ColumnTransfer EvenPair
variable {L t p : ℕ} {X : ℕ → ℕ}

def word (X : ℕ → ℕ) (i : ℕ) := X (i/2) + 2*(i%2)

theorem paired (sep : ∀ i j, i<j → j<L → X i+2<X j)
    (cert : ∀ e, Rows L t e → (e.value p X).Prime) :
    DivisiblePD.OK (2*L) (2*t) (word X) := by
  constructor
  · intro i j hi hj f
    unfold word at f
    rcases lt_trichotomy (i/2) (j/2) with lt|eq|gt
    · have r := sep _ _ lt (by omega)
      omega
    · rw [eq] at f
      omega
    · have r := sep _ _ gt (by omega)
      omega
  · intro i j hi hj e
    rcases e with s|s
    · unfold Jump at s
      by_cases even : i%2=0
      · have f : word X j = word X i + 2 := by
          unfold word
          rw [show j/2=i/2 by omega]
          omega
        unfold Good
        rw [f,show ((word X i:ℤ)-↑(word X i+2)).natAbs=2 by omega]
        exact Nat.prime_two
      · have a : Jump L (i/2) (j/2) 1 := by unfold Jump; omega
        have r := cert _ (.short _ _ (by omega) (by omega) a)
        simp only [Form.value,Nat.zero_mul,Nat.zero_add,Nat.add_zero] at r
        rw [show word X i=X (i/2)+2 by unfold word; omega,
          show word X j=X (j/2) by unfold word; omega]
        exact Good.symm r
    · unfold Jump at s
      have a : Jump L (i/2) (j/2) t := by unfold Jump; omega
      have r := cert _ (.long _ _ (by omega) (by omega) a)
      simp only [Form.value,Nat.zero_mul,Nat.zero_add,Nat.add_zero] at r
      unfold word
      rw [show i%2=j%2 by omega,Nat.add_comm (X (i/2)),Nat.add_comm (X (j/2))]
      exact (Good.symm r).shift _

theorem two (gt : SimpleForms) (ht : 3≤t) (odd : t%2=1)
    (even : L%2=0) (large : 2*t<L) : PD (2*L) (2*t) := by
  obtain ⟨w,s,m⟩ := supports ht large
  obtain ⟨p,X,_,sep,_,cert⟩ := gt L (Rows L t) w s m (admissible ht odd even large)
  exact DivisiblePD.of_ok (by omega) (by omega) (paired sep cert)

theorem even_width (gt : SimpleForms) (ht : 3≤t) (odd : t%2=1)
    (even : L%2=0) (large : 2*t<L) {g : ℕ} (hg : 2≤g) (eg : g%2=0) :
    PD (L*g) (t*g) := by
  have base := two gt ht odd even large
  rw [Nat.mul_comm 2 L,Nat.mul_comm 2 t] at base
  have a := transfer L t 2 ((g-2)/2) (by omega) large.le (by decide) base
  rw [show 2+2*((g-2)/2)=g by omega] at a
  exact a

end EvenHeight

#check EvenHeight.two
#print axioms EvenHeight.paired
#print axioms EvenHeight.two
#print axioms EvenHeight.even_width
