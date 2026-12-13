import OHSmall
import EHFloor

namespace OddHeight
variable {a d u v w : ℕ}

def level (M u v r : ℕ) := (u*r+(M+u-v))/M

lemma level_zero (hit : Witness a d u v w) : level (a+d) u v 0=0 := by
  unfold Witness at hit
  unfold level
  rw [Nat.mul_zero,zero_add,Nat.div_eq_of_lt (by omega)]

lemma level_shift (hit : Witness a d u v w) (r : ℕ) :
    level (a+d) u v (a+d+r)=level (a+d) u v r+u := by
  unfold Witness at hit
  unfold level
  rw [Nat.mul_add,show u*(a+d)+u*r+(a+d+u-v)=u*r+(a+d+u-v)+u*(a+d) by omega]
  exact Nat.add_mul_div_right _ _ (by omega)

lemma level_a1 (ha : 4≤a) (hit : Witness a d u v w) :
    level (a+d) u v (a-1)=3*w+1 := by
  unfold Witness at hit
  have e : u*(a-1)+u=a*u := by
    rw [← Nat.mul_succ,show (a-1).succ=a by omega,Nat.mul_comm]
  have b : u*(a-1)+(a+d+u-v)=0+(3*w+1)*(a+d) := by
    rw [Nat.add_mul,one_mul]; omega
  unfold level
  rw [b,Nat.add_mul_div_right _ _ (by omega),Nat.zero_div,zero_add]

lemma level_a0 (hit : Witness a d u v w) : level (a+d) u v a=3*w+2 := by
  unfold Witness at hit
  have b : u*a+(a+d+u-v)=(u-(a+d))+(3*w+2)*(a+d) := by
    rw [Nat.mul_comm u a,Nat.add_mul]; omega
  unfold level
  rw [b,Nat.add_mul_div_right _ _ (by omega),Nat.div_eq_of_lt (by omega),zero_add]

lemma level_m1 (hit : Witness a d u v w) : level (a+d) u v (a+d-1)+1=u := by
  unfold Witness at hit
  have e : u*(a+d-1)+u=u*(a+d) := by rw [← Nat.mul_succ,show (a+d-1).succ=a+d by omega]
  have e' : (u-1)*(a+d)+(a+d)=u*(a+d) := by
    rw [← Nat.succ_mul,show (u-1).succ=u by omega]
  have b : u*(a+d-1)+(a+d+u-v)=(2*(a+d)-v)+(u-1)*(a+d) := by omega
  unfold level
  rw [b,Nat.add_mul_div_right _ _ (by omega),Nat.div_eq_of_lt (by omega)]
  omega

lemma level_jump (hit : Witness a d u v w) (r s : ℕ) (step : s=1 ∨ s=a) :
    level (a+d) u v (r+s)%3 ≠ level (a+d) u v r%3 := by
  unfold Witness at hit
  unfold level
  rw [Nat.mul_add,show u*r+u*s+(a+d+u-v)=(u*r+(a+d+u-v))+u*s by omega]
  have pos : 0<a+d := by omega
  rcases step with eq|eq <;> rw [eq]
  · rw [Nat.mul_one]
    have b := EvenHeight.carry (x:=u*r+(a+d+u-v)) (b:=1) (y:=u) pos
      (by rw [Nat.mul_one]; omega) (by rw [Nat.mul_one]; omega)
    omega
  · rw [Nat.mul_comm u a]
    have e : (a+d)*(3*w+1)=3*w*(a+d)+(a+d) := by
      rw [Nat.mul_comm,Nat.add_mul,one_mul]
    by_cases top : v=2*(a+d)
    · have e' : a*u=(3*w+2)*(a+d) := by rw [Nat.add_mul];omega
      rw [e',Nat.add_mul_div_right _ _ pos]
      omega
    · have b := EvenHeight.carry (x:=u*r+(a+d+u-v)) (b:=3*w+1) (y:=a*u) pos
        (by omega) (by omega)
      omega

end OddHeight
#print axioms OddHeight.level_a0
#print axioms OddHeight.level_jump
