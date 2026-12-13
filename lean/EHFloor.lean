import CTGrid

namespace EvenHeight
open ColumnTransfer
variable {L t : ℕ}

def scale (L t : ℕ) := 3*(L/(3*t)+1)
def shade (L a i : ℕ) := (a*i)/L

theorem scale_ok (ht : 3≤t) (odd : t%2=1) (even : L%2=0) (large : 2*t<L) :
    0<scale L t ∧ scale L t<L ∧ L<scale L t*t ∧ scale L t*t<2*L := by
  have eq : scale L t*t=3*t*(L/(3*t))+3*t := by
    unfold scale
    rw [Nat.mul_right_comm,Nat.mul_add,Nat.mul_one]
  have r := Nat.mod_lt L (show 0<3*t by omega)
  have d := Nat.div_add_mod L (3*t)
  have lo : L<scale L t*t := by omega
  have hi : scale L t*t<2*L := by
    by_cases a : L<3*t
    · rw [eq,Nat.div_eq_of_lt a,Nat.mul_zero]
      omega
    · have : 3*t<L := by omega
      omega
  have b := Nat.mul_le_mul_left (scale L t) ht
  rw [Nat.mul_comm _ 3] at b
  have pos : 0<scale L t := Nat.mul_pos (by decide : 0<3) (Nat.succ_pos _)
  omega

-- With b=0 or b=1, this takes care of carries in the floor function.
lemma carry {x y b : ℕ} (h : 0<L) (lo : L*b≤y) (hi : y<L*b+L) :
    x/L+b ≤ (x+y)/L ∧ (x+y)/L ≤ x/L+b+1 := by
  have a := Nat.div_add_mod x L
  have c := Nat.div_add_mod (x+y) L
  have u := Nat.mod_lt x h
  have v := Nat.mod_lt (x+y) h
  constructor
  · apply Nat.le_of_lt_succ
    apply Nat.lt_of_mul_lt_mul_left (a:=L)
    simp only [Nat.succ_eq_add_one,Nat.mul_add,Nat.mul_one]
    omega
  · apply Nat.le_of_lt_succ
    apply Nat.lt_of_mul_lt_mul_left (a:=L)
    simp only [Nat.succ_eq_add_one,Nat.mul_add,Nat.mul_one]
    omega

lemma cyclic_carry {a i j s b : ℕ} (h : 0<L) (lo : L*b≤a*s) (hi : a*s<L*b+L)
    (step : Jump L i j s) :
    ∃ c : ℕ, (c=0 ∨ c=a) ∧ shade L a i+b ≤ shade L a j+c ∧
      shade L a j+c ≤ shade L a i+b+1 := by
  have f := carry (x:=a*i) h lo hi
  rw [← Nat.mul_add] at f
  unfold shade
  rcases step with no|wrap
  · rw [no] at f
    exact ⟨0,Or.inl rfl,by omega⟩
  · rw [wrap,Nat.mul_add,Nat.add_mul_div_right _ _ h] at f
    exact ⟨a,Or.inr rfl,f⟩

end EvenHeight
#print axioms EvenHeight.scale_ok
#print axioms EvenHeight.cyclic_carry
