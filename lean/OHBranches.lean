import OHInverse
import OHTwist
import OHSmall
import OHSeedsE6
import OHSeedsE8
import OHSeedsE14
import OHSeedsE28
import OHSeedsE38

namespace OddHeight
open ColumnTransfer Strip
set_option maxHeartbeats 3500000

lemma nearby {x h : ℕ} (hx : x=h+1 ∨ x+1=h ∨ x=2*h+1) : Sign h x 1 := by
  rcases hx with e|e|e
  · left; simp [Nat.ModEq,e]
  · right; simp [Nat.ModEq,e]
  · left; simp [Nat.ModEq,e]

lemma fourCases {a d h k : ℕ} (cases : Cases a d)
    (size : h=2*a+d) (hk : 6≤k) (lt : k<h) (even : k%2=0)
    (s : Sign h (a*k) 1) : PD (2*h) k := by
  subst h
  rcases cases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have eq := (s.compare (y:=14) (by decide)).below lt (by decide)
    rw [show k=14 by omega]
    exact directE14
  · have eq := (s.compare (y:=28) (by decide)).below lt (by decide)
    rw [show k=28 by omega]
    exact directE28
  · have eq := (s.compare (y:=8) (by decide)).below lt (by decide)
    rw [show k=8 by omega]
    exact directE8
  · have eq := (s.compare (y:=38) (by decide)).below lt (by decide)
    rw [show k=38 by omega]
    exact directE38

/- What remains after the strip reductions: exactly a separated block frame
   together with either an explicit hit or the range of the lattice lemma. -/
def Residual (h k : ℕ) : Prop :=
  ∃ a d : ℕ, h=2*a+d ∧ 4≤a ∧ 5≤d ∧ d%2=1 ∧ a.gcd d=1 ∧
    (a+1<d ∨ d+1<a) ∧ (2*a+1<d ∨ d+1<2*a) ∧ d+3≠a ∧ a≠2*d+1 ∧
    Sign h (a*k) 1 ∧ ((∃ u v w, Witness a d u v w) ∨ 49≤a+d)

lemma branches (h t : ℕ) (hh : h%2=1) (ht : 2≤t) (lt : 2*t<h)
    (cop : h.gcd t=1) : PD (2*h) (2*t) ∨ Residual h (2*t) := by
  by_cases b : t=2
  · left; subst t; exact direct4 h hh (by omega)
  by_cases c : h<9
  · left
    rw [show h=7 by omega, show t=3 by omega]
    exact directE6
  have co : (2*t).Coprime h := Nat.Coprime.mul_left
    (Nat.coprime_two_left.mpr ⟨h/2,by omega⟩) (Nat.Coprime.symm cop)
  obtain ⟨a,d,pa,size,small,s⟩ := inverse (by omega) co
  have cp := s.coprime
  have aa : a<h := by omega
  by_cases da : a<4
  · left
    apply stripA hh (by omega) (by omega) lt cp aa s
    rcases (show a=1 ∨ a=2 ∨ a=3 by omega) with e|e|e
    · rw [e]; exact hasA1 h (by omega) hh
    · rw [e]; exact hasA2 h (by omega) hh
    · rw [e] at s ⊢
      have eq := s.small (by omega) (by omega)
      exact hasA3 h (by omega) (by omega)
  obtain ⟨ds,ad⟩ := inverse_d size s
  have pd : d%2=1 := by omega
  by_cases f : d<5
  · left
    rcases (show d=1 ∨ d=3 by omega) with e|e
    · rw [e,Nat.one_mul] at ds
      have := ds.below (by omega) (by omega)
      omega
    · rw [e] at ds
      have := ds.small (by omega) (by omega)
      exact byThree _ _ (by omega) (by omega) (by omega) (by omega) (by omega)
  have neq : a≠d := by
    intro e
    rw [e,Nat.gcd_self] at ad
    omega
  by_cases sep1 : a+1<d ∨ d+1<a
  case neg =>
    left
    have eq := (s.compare (y:=3) (nearby (by omega))).below lt (by omega)
    exact stripC hh (by omega) (by omega) lt (by omega : 2*t+3=h)
      (hasC3 _ (by omega) hh)
  have sep2 : 2*a+1<d ∨ d+1<2*a := by
    by_contra! close
    have eq := (s.compare (y:=4) (nearby (by omega))).below lt (by omega)
    omega
  by_cases e3 : d+3=a
  · left
    have eq := tripleLine s (by omega) hh (by omega) (by omega) lt (by omega) (by omega)
    exact bySix (a-1) _ _ (by omega) (by omega) (by omega) eq
  by_cases e4 : a=2*d+1
  · left
    have eq := (s.compare (y:=5) (nearby (by omega))).below lt (by omega)
    exact stripC hh (by omega) (by omega) lt (by omega : 2*t+5=h)
      (hasC5 _ (by omega) hh)
  by_cases large : 49≤a+d
  · exact .inr ⟨a,d,size,by omega,by omega,pd,ad,sep1,sep2,e3,e4,s,.inr large⟩
  rcases finite_tail a d (by omega) (by omega) pd ad sep1 sep2 e3 e4 (by omega) with cases|hit
  · exact .inl (fourCases cases size (by omega) lt (by omega) s)
  · exact .inr ⟨a,d,size,by omega,by omega,pd,ad,sep1,sep2,e3,e4,s,.inl hit⟩

end OddHeight
#print axioms OddHeight.fourCases
#print axioms OddHeight.branches
