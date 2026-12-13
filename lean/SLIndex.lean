import Init

namespace ThreeSlopes

-- c=2: offsets 2 and 3.  c=3: same layer of the next triple
-- (offset 3) or its cyclic successor (offset 4, or 1 on layer 2).
abbrev Forward (c i j : Nat) :=
  i+3=j ∨ (c=2 ∧ i+2=j) ∨
  (c=3 ∧ i%3=2 ∧ i+1=j) ∨ (c=3 ∧ i%3≠2 ∧ i+4=j)

abbrev Edge (c n i j : Nat) := Forward c i j ∨ Forward c i (j+n)

abbrev Lines (h t : Nat) := h=3*t-1 ∨ h=3*t+1
abbrev Lands (n x y s : Nat) := x+s=y ∨ x+s=y+n
abbrev Linked (c n i j : Nat) := Edge c n i j ∨ Edge c n j i

-- The inputs lie below 3m. Reducing by 0, 1 or 2 copies of m suffices.
def reduce3 (m x : Nat) := if x<m then x else if x<2*m then x-m else x-2*m

abbrev Rep (m x z : Nat) := z<m ∧ (x=z ∨ x=z+m ∨ x=z+2*m)

theorem reduction {m x : Nat} (e : x<3*m) : Rep m x (reduce3 m x) := by
  unfold Rep reduce3
  split
  · omega
  · split <;> omega

-- A: multiply by 3 modulo 2h.
def chartA (h x : Nat) := reduce3 (2*h) (3*x)

theorem rangeA {h x : Nat} (hx : x<2*h) : chartA h x<2*h :=
  (reduction (m:=2*h) (x:=3*x) (by omega)).1

theorem injA {h t x y : Nat} (ht : 2 ≤ t) (line : Lines h t)
    (hx : x<2*h) (hy : y<2*h) (e : chartA h x=chartA h y) : x=y := by
  have a : Rep (2*h) (3*x) (chartA h x) := reduction (by omega)
  have b : Rep (2*h) (3*y) (chartA h y) := reduction (by omega)
  unfold Rep at a b
  unfold Lines at line
  omega

theorem edgeA {h t x y s : Nat} (ht : 2 ≤ t) (line : Lines h t)
    (hx : x<2*h) (hy : y<2*h) (step : s=1 ∨ s=2*t) (e : Lands (2*h) x y s) :
    Linked 2 (2*h) (chartA h x) (chartA h y) := by
  have a : Rep (2*h) (3*x) (chartA h x) := reduction (by omega)
  have b : Rep (2*h) (3*y) (chartA h y) := reduction (by omega)
  unfold Rep at a b
  unfold Lands at e
  unfold Lines at line
  have three {i j : Nat} (g : Lands (2*h) i j 3) : Edge 2 (2*h) i j := by
    rcases g with g|g
    · exact Or.inl (Or.inl g)
    · exact Or.inr (Or.inl g)
  have two {i j : Nat} (g : Lands (2*h) i j 2) : Edge 2 (2*h) i j := by
    rcases g with g|g
    · exact Or.inl (Or.inr (Or.inl ⟨rfl,g⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨rfl,g⟩))
  rcases step with short|long
  · exact Or.inl (three (by unfold Lands; omega))
  · rcases line with minus|plus
    · exact Or.inl (two (by unfold Lands; omega))
    · exact Or.inr (two (by unfold Lands; omega))

-- B: the two residues (x mod h, x mod 3), flattened triple by triple.
def chartB (h x : Nat) := 3*reduce3 h x+x%3

theorem rangeB {h x : Nat} (hx : x<3*h) : chartB h x<3*h := by
  have a := (reduction hx).1
  unfold chartB
  omega

theorem injB {h t x y : Nat} (ht : 2 ≤ t) (line : Lines h t)
    (hx : x<3*h) (hy : y<3*h) (e : chartB h x=chartB h y) : x=y := by
  have a := reduction hx
  have b := reduction hy
  unfold Rep at a b
  unfold chartB at e
  unfold Lines at line
  have z : reduce3 h x=reduce3 h y := by omega
  have l : x%3=y%3 := by omega
  omega

-- One step between adjacent triples, with either a fixed or advanced layer.
theorem triple_step {h i j b d : Nat} (hb : b<3) (hd : d<3)
    (advance : Lands h i j 1) (layer : b=d ∨ b+1=d ∨ b+1=d+3) :
    Edge 3 (3*h) (3*i+b) (3*j+d) := by
  have m : (3*i+b)%3=b := by omega
  unfold Lands at advance
  unfold Edge Forward
  omega

theorem edgeB {h t x y s : Nat} (ht : 2 ≤ t) (line : Lines h t)
    (hx : x<3*h) (hy : y<3*h) (step : s=1 ∨ s=3*t) (e : Lands (3*h) x y s) :
    Linked 3 (3*h) (chartB h x) (chartB h y) := by
  have a := reduction hx
  have b := reduction hy
  unfold Rep at a b
  unfold Lands at e
  unfold Lines at line
  unfold chartB
  rcases step with short|long
  · apply Or.inl
    apply triple_step (by omega) (by omega)
    · unfold Lands; omega
    · omega
  · have same : x%3=y%3 := by omega
    rcases line with minus|plus
    · exact Or.inl (triple_step (by omega) (by omega) (by unfold Lands; omega) (Or.inl same))
    · exact Or.inr (triple_step (by omega) (by omega) (by unfold Lands; omega) (Or.inl same.symm))

end ThreeSlopes

#print axioms ThreeSlopes.injA
#print axioms ThreeSlopes.edgeA
#print axioms ThreeSlopes.injB
#print axioms ThreeSlopes.edgeB
