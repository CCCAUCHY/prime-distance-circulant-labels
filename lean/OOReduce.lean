import OOSeeds
import OHInverse

namespace OddOdd
open OddHeight OddHeight.Strip ColumnTransfer
variable {n a : ℕ}

lemma oneEdge {r : Rule} {f : Word} {x y d : ℕ} (g : OK r n f)
    (w : r.width=1) (hx : x<n) (hy : y<n) (arc : Arc r d 0)
    (step : Jump n x y d) : Good (f x 0) (f y 0) := by
  apply g.edges _ _ _ _ _ _ hx (by omega) hy (by omega) arc
  simp only [Move,w,Nat.mod_one,and_true]
  exact step

theorem unit {m t : ℕ} {r : Rule} (ha : 2≤a) (le : 2*a≤n)
    (cop : n.gcd m=1) (hm : m<n) (ht : t<n) (sign : Sign n (m*a) t)
    (width : r.width=1) (arc1 : Arc r m 0) (arc2 : Arc r t 0) (word : Has r n) :
    PD n a := by
  obtain ⟨f,g⟩ := word
  have small (x : ℕ) : m*x%n<n := Nat.mod_lt _ (by omega)
  apply DivisiblePD.of_ok (w:=fun x => f (m*x%n) 0) ha le
  constructor
  · intro i j hi hj e
    have b := (g.inj _ 0 _ 0 (small i) (by omega) (small j) (by omega) e).1
    exact (Nat.ModEq.cancel_left_of_coprime cop (a:=i) (b:=j) b).eq_of_lt_of_lt hi hj
  · intro i j hi hj step
    rcases step with s|s
    · have v := smallStep (a:=m) (dvd_refl n) s
      rw [Nat.mul_one] at v
      exact oneEdge g width (small _) (small _) arc1 (unfoldJump (small i) (small j) hm v)
    · rcases oriented (dvd_refl n) s ht sign with v|v
      · exact oneEdge g width (small _) (small _) arc2 v
      · exact (oneEdge g width (small _) (small _) arc2 v).symm

theorem three (odd : n%2=1) (size : 9≤n) : PD n 3 :=
  unit (m:=1) (t:=3) (by decide) (by omega) (by simp) (by omega) (by omega)
    (.inl (by simp [Nat.ModEq])) rfl (.inl ⟨rfl,rfl⟩) (.inr ⟨rfl,rfl⟩)
    (familyK3 odd size)

theorem gapThree (odd : n%2=1) (ha : 5≤a) (size : n=2*a+3) : PD n a := by
  have cop : n.gcd 2=1 := by rw [Nat.gcd_comm,Nat.gcd_rec,odd]; decide
  have sg : Sign n (2*a) 3 := .inr (by rw [← size]; simp [Nat.ModEq])
  exact unit (by omega) (by omega) cop (by omega) (by omega) sg rfl
    (.inl ⟨rfl,rfl⟩) (.inr ⟨rfl,rfl⟩) (familyB23 odd (by omega))

theorem lineThree (odd : n%2=1) (ha : 5≤a)
    (line : 3*a=n+2 ∨ 3*a+2=n) : PD n a := by
  have cop : n.gcd 3=1 := by
    rw [Nat.gcd_comm,Nat.gcd_rec]
    rcases (show n%3=1 ∨ n%3=2 by omega) with e|e <;> rw [e] <;> decide
  have sg : Sign n (3*a) 2 := by
    rcases line with e|e
    · left; simp [Nat.ModEq,e]
    · right; simp [Nat.ModEq,e]
  exact unit (by omega) (by omega) cop (by omega) (by omega) sg rfl
    (.inr ⟨rfl,rfl⟩) (.inl ⟨rfl,rfl⟩) (familyB23 odd (by omega))

theorem lineFour (odd : n%2=1) (ha : 5≤a)
    (line : 4*a=n+1 ∨ 4*a+1=n) : PD n a := by
  have sg : Sign n (4*a) 1 := by
    rcases line with e|e
    · left; simp [Nat.ModEq,e]
    · right; simp [Nat.ModEq,e]
  exact unit (by omega) (by omega) sg.coprime.symm (by omega) (by omega) sg rfl
    (.inr ⟨rfl,rfl⟩) (.inl ⟨rfl,rfl⟩) (familyK4 odd (by omega))

theorem lineFive (odd : n%2=1) (ha : 5≤a) (size : 15≤n)
    (line : 5*a=2*n+1 ∨ 5*a+1=2*n) : PD n a := by
  have sg : Sign n (5*a) 1 := by
    rcases line with e|e
    · left; simp [Nat.ModEq,e,two_mul,Nat.add_assoc]
    · right; simp [Nat.ModEq,e,two_mul]
  exact unit (by omega) (by omega) sg.coprime.symm (by omega) (by omega) sg rfl
    (.inr ⟨rfl,rfl⟩) (.inl ⟨rfl,rfl⟩) (familyK5 odd size)

end OddOdd
#print axioms OddOdd.unit
#print axioms OddOdd.three
#print axioms OddOdd.gapThree
#print axioms OddOdd.lineThree
#print axioms OddOdd.lineFour
#print axioms OddOdd.lineFive
