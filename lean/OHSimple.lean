import OHBlocks
namespace OddHeight
set_option maxHeartbeats 18000000
set_option maxRecDepth 8192
variable {a d i j z k u v w b : ℕ}

theorem Link.range (fr : Frame a d) (e : Link a d i j z k) :
    i≠j ∧ (2 ≤ i ∨ 2≤j) ∧ k<2 := by
  have := fr.ha
  have := fr.hd
  cases e <;> omega

theorem Link.support (fr : Frame a d) (e : Link a d i j z k) (f : Link a d u v w b)
    (eq : i=u ∧ j=v ∨ i=v ∧ j=u) : i=u ∧ j=v ∧ z=w := by
  have := fr.ha
  have := fr.hd
  have := fr.sep
  have := fr.sep'
  cases e <;> cases f <;> omega

end OddHeight
#print axioms OddHeight.Link.range
#print axioms OddHeight.Link.support
