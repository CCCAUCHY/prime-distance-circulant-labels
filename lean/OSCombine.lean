import OSEntry
import OSGap
import OSSmall
import CTTransfer

namespace OddSlope
open ColumnTransfer ThreeSlopes

abbrev Target (q t h : ℕ) := h=(2*q+1)*t-1 ∨ h=(2*q+1)*t+1

-- Height expansion keeps the actual long step fixed.
theorem stretch {c H t u : ℕ} (w : Entry (c*H) (c*t)) :
    PD ((H+2*t*u)*c) (t*c) := by
  have a := height (c*H) (c*t) w u
  have eq : (H+2*t*u)*c=c*H+2*(c*t)*u := by
    rw [Nat.add_mul,Nat.mul_comm H c,Nat.mul_right_comm (2*t) u c,
        Nat.mul_assoc 2 t c,Nat.mul_comm t c]
  rw [eq,Nat.mul_comm t c]
  exact a

theorem combine (q t r h : ℕ) (hq : 1 ≤ q) (ht : 2 ≤ t) (hr : 2 ≤ r)
    (target : Target q t h)
    (base : ∀ H, Lines H t → Entry (2*H) (2*t) ∧ Entry (3*H) (3*t)) :
    PD (h*r) (t*r) := by
  have form : (2*q+1)*t=3*t+2*t*(q-1) := by
    calc
      (2*q+1)*t = (3+2*(q-1))*t := by rw [show 2*q+1=3+2*(q-1) by omega]
      _ = 3*t+2*t*(q-1) := by rw [Nat.add_mul,Nat.mul_right_comm 2]
  unfold Target at target
  have hh : 2*t ≤ h := by omega
  let H := h-2*t*(q-1)
  have line : Lines H t := by unfold Lines H; omega
  have eq : H+2*t*(q-1)=h := by unfold H; omega
  obtain ⟨w₂,w₃⟩ := base H line
  by_cases ev : r%2=0
  · have b := stretch (u:=q-1) w₂
    rw [eq] at b
    have a := transfer h t 2 ((r-2)/2) (by omega) hh (by decide) b
    rw [show 2+2*((r-2)/2)=r by omega] at a
    exact a
  · have b := stretch (u:=q-1) w₃
    rw [eq] at b
    have a := transfer h t 3 ((r-3)/2) (by omega) hh (by decide) b
    rw [show 3+2*((r-3)/2)=r by omega] at a
    exact a

theorem via_pair (q t r h p d : ℕ) (hq : 1 ≤ q) (ht : 2 ≤ t) (hr : 2 ≤ r)
    (target : Target q t h) (cert : Cases d)
    (bound : 2000*(t+1)<p) (hp : p.Prime) (hd : (p+d).Prime) : PD (h*r) (t*r) := by
  apply combine q t r h hq ht hr target
  intro H line
  by_cases short : t ≤ 3
  · exact small t H ht short line
  · exact two_entries (by omega) line cert bound hp hd

theorem both_signs {q t r : ℕ}
    (f : ∀ h, Target q t h → PD (h*r) (t*r)) :
    PD (((2*q+1)*t-1)*r) (t*r) ∧ PD (((2*q+1)*t+1)*r) (t*r) :=
  ⟨f _ (Or.inl rfl),f _ (Or.inr rfl)⟩

end OddSlope
#print axioms OddSlope.combine
#print axioms OddSlope.via_pair
