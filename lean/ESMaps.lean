import ESIndex

namespace FourCharts

-- Five possible quotients suffice after the rotation by i.
def red (n z : Nat) : Nat :=
  if z<n then z else if z<2*n then z-n else if z<3*n then z-2*n
  else if z<4*n then z-3*n else z-4*n

abbrev Eq5 (n z r : Nat) :=
  z=r ∨ z=r+n ∨ z=r+2*n ∨ z=r+3*n ∨ z=r+4*n
abbrev Rep (n z r : Nat) := r<n ∧ Eq5 n z r

theorem spec {n z : Nat} (a : z<5*n) : Rep n z (red n z) := by
  unfold Rep Eq5 red
  split <;> first | omega | (split <;> first | omega | (split <;> first | omega | (split <;> omega)))

theorem endpoint {n z j : Nat} (hj : j<n) (e : Eq5 n z j) : red n z=j := by
  unfold Eq5 at e
  have := spec (n:=n) (z:=z) (by omega)
  unfold Rep Eq5 at this
  omega

def chartA (h i x : Nat) := red (2*h) (4*x+i+x%2)
def chartB (h i x : Nat) := red (3*h) (4*x+i)

theorem specA {h i x : Nat} (hi : i<2*h) (hx : x<2*h) :
    Rep (2*h) (4*x+i+x%2) (chartA h i x) := spec (by omega)

theorem specB {h i x : Nat} (hi : i<3*h) (hx : x<3*h) :
    Rep (3*h) (4*x+i) (chartB h i x) := spec (by omega)

set_option maxHeartbeats 3000000

theorem injA {h i x y : Nat} (odd : h%2=1) (hi : i<2*h)
    (hx : x<2*h) (hy : y<2*h) (e : chartA h i x=chartA h i y) : x=y := by
  have u := (specA hi hx).2
  have v := (specA hi hy).2
  unfold Eq5 at u v
  have same : x%2=y%2 := by omega
  omega

theorem injB {h i x y : Nat} (odd : h%2=1) (hi : i<3*h)
    (hx : x<3*h) (hy : y<3*h) (e : chartB h i x=chartB h i y) : x=y := by
  have u := (specB hi hx).2
  have v := (specB hi hy).2
  unfold Eq5 at u v
  omega

theorem along {n c x y d : Nat} (f : Forward c x (x+d)) (e : Lands n x y d) : Edge c n x y := by
  rcases e with a|a
  · rw [a] at f; exact Or.inl f
  · rw [a] at f; exact Or.inr f

theorem stepA {h i x y : Nat} (big : 7 ≤ h) (hi : i<2*h) (ev : i%2=0)
    (hx : x<2*h) (hy : y<2*h) (e : Lands (2*h) x y 1) :
    Edge 2 (2*h) (chartA h i x) (chartA h i y) := by
  have u := specA hi hx
  have v := specA hi hy
  unfold Rep Eq5 at u v
  unfold Lands at e
  have parity : chartA h i x%2=x%2 := by omega
  by_cases p : x%2=0
  · exact along (d:=5) (by unfold Forward; omega) (by unfold Lands; omega)
  · exact along (d:=3) (by unfold Forward; omega) (by unfold Lands; omega)

theorem stepB {h i x y : Nat} (big : 7 ≤ h) (hi : i<3*h)
    (hx : x<3*h) (hy : y<3*h) (e : Lands (3*h) x y 1) :
    Edge 3 (3*h) (chartB h i x) (chartB h i y) := by
  have u := specB hi hx
  have v := specB hi hy
  unfold Rep Eq5 at u v
  unfold Lands at e
  exact along (d:=4) (by unfold Forward; omega) (by unfold Lands; omega)

theorem longA {h t i x y : Nat} (big : 7 ≤ h) (line : Lines h t) (hi : i<2*h)
    (hx : x<2*h) (hy : y<2*h) (e : Lands (2*h) x y (2*t)) :
    Linked 2 (2*h) (chartA h i x) (chartA h i y) := by
  have u := specA hi hx
  have v := specA hi hy
  unfold Rep Eq5 at u v
  unfold Lands at e
  have same : x%2=y%2 := by omega
  rcases line with minus|plus
  · exact Or.inl (along (d:=2) (by unfold Forward; omega) (by unfold Lands; omega))
  · exact Or.inr (along (d:=2) (by unfold Forward; omega) (by unfold Lands; omega))

theorem longB {h t i x y : Nat} (big : 7 ≤ h) (line : Lines h t) (hi : i<3*h)
    (hx : x<3*h) (hy : y<3*h) (e : Lands (3*h) x y (3*t)) :
    Linked 3 (3*h) (chartB h i x) (chartB h i y) := by
  have u := specB hi hx
  have v := specB hi hy
  unfold Rep Eq5 at u v
  unfold Lands at e
  rcases line with minus|plus
  · exact Or.inl (along (d:=3) (by unfold Forward; omega) (by unfold Lands; omega))
  · exact Or.inr (along (d:=3) (by unfold Forward; omega) (by unfold Lands; omega))

end FourCharts
#print axioms FourCharts.injA
#print axioms FourCharts.injB
#print axioms FourCharts.stepA
#print axioms FourCharts.stepB
#print axioms FourCharts.longA
#print axioms FourCharts.longB
