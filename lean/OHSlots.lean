import OHBlocks
namespace OddHeight
set_option maxHeartbeats 16000000
set_option maxRecDepth 8192
variable {a d i j z k u v w b : ℕ}

theorem Link.outgoing (fr : Frame a d) (e : Link a d i j z k) (f : Link a d u v w b)
    (sm : i=u) (eq : k=b) (big : 2 ≤ i) : j=v ∧ z=w := by
  have := fr.ha
  have := fr.hd
  cases e <;> cases f <;> omega

theorem Link.incoming (fr : Frame a d) (e : Link a d i j z k) (f : Link a d u v w b)
    (sm : j=v) (eq : k=b) (big : 2≤j) : i=u ∧ z=w := by
  have := fr.ha
  have := fr.hd
  cases e <;> cases f <;> omega

end OddHeight
#print axioms OddHeight.Link.outgoing
#print axioms OddHeight.Link.incoming
