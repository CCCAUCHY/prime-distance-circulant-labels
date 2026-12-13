import Init

namespace FourCharts

-- c=2: next pair, same layer, or two pairs ahead, opposite layer.
-- c=3: fixed cyclic steps 3 and 4, even for seed lengths not divisible by 3.
abbrev Forward (c i j : Nat) :=
  (c=2 ∧ (i+2=j ∨ (i%2=0 ∧ i+5=j) ∨ (i%2=1 ∧ i+3=j))) ∨
  (c=3 ∧ (i+3=j ∨ i+4=j))

abbrev Edge (c n i j : Nat) := Forward c i j ∨ Forward c i (j+n)
abbrev Lines (h t : Nat) := h=4*t-1 ∨ h=4*t+1
abbrev Lands (n x y s : Nat) := x+s=y ∨ x+s=y+n
abbrev Linked (c n i j : Nat) := Edge c n i j ∨ Edge c n j i

end FourCharts
