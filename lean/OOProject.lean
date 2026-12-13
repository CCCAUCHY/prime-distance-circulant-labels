import OHBlocks

namespace OddOdd
open OddHeight
set_option maxHeartbeats 4500000
variable {a d r b i o z c j p : ℕ}

/-- Identifying the two layers leaves the same offset and the same
    compressed block at each row. -/
lemma sameRow (fr : Frame a d) (P : Part a d r b i o)
    (Q : Part a d z c j p) (eq : r=z) : i/2=j/2 ∧ o=p := by
  have := fr.ha
  have := fr.hd
  cases P <;> cases Q <;> omega

lemma separate (fr : Frame a d) (P : Part a d r b i o)
    (Q : Part a d z c j p) (eq : i/2=j/2) (off : o=p) : r=z := by
  have := fr.ha
  have := fr.hd
  cases P <;> cases Q <;> omega

end OddOdd
#print axioms OddOdd.sameRow
#print axioms OddOdd.separate
