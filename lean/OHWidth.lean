import OHSystem
import OHBranches
import OHGeometry

namespace OddHeight
open Strip ColumnTransfer
set_option maxHeartbeats 1300000

theorem blocks {a d u v w : ℕ} (gt : WideForms) (fr : Frame a d)
    (hit : Witness a d u v w) : Has (A a) (2*a+d) := by
  obtain ⟨q,x,_,sep,_,prime⟩ := gt (2*(a+d)) (Conditions a d)
    (sizes fr) (supports fr) (plain a d) (admissible fr hit)
  have pick (r b : ℕ) : ∃ y : ℕ, r<2*a+d → b<2 → ∃ i o,
      Part a d r b i o ∧ y=x i+o := by
    by_cases valid : r<2*a+d ∧ b<2
    · obtain ⟨i,o,h⟩ := cover fr r b valid.1 valid.2
      exact ⟨x i+o,fun _ _ => ⟨i,o,h,rfl⟩⟩
    · exact ⟨0,fun hr hb => (valid ⟨hr,hb⟩).elim⟩
  let f : Word := fun r b => Classical.choose (pick r b)
  have spec (r b : ℕ) (hr : r<2*a+d) (hb : b<(A a).width) :
      ∃ i o, Part a d r b i o ∧ f r b=x i+o :=
    Classical.choose_spec (pick r b) hr hb
  refine ⟨f,?_,?_⟩
  · intro r b z c hr hb hz hc eq
    obtain ⟨i,o,P,hP⟩ := spec r b hr hb
    obtain ⟨j,p,Q,hQ⟩ := spec z c hz hc
    have L := P.bounds fr
    have R := Q.bounds fr
    rcases lt_trichotomy i j with l|l|l
    · have := sep i j l R.2.2.1; omega
    · subst j
      exact P.separate fr Q rfl (by omega)
    · have := sep j i l L.2.2.1; omega
  · intro r b z c s t hr hb hz hc arc move
    obtain ⟨i,o,P,hP⟩ := spec r b hr hb
    obtain ⟨j,p,Q,hQ⟩ := spec z c hz hc
    rw [hP,hQ]
    cases route fr P Q arc move with
    | inner eq good =>
      rw [eq]
      exact good.shift _
    | outer e no layer =>
      have g := prime _ (.ext P Q arc no layer e)
      rw [canonical_value] at g
      exact Good.symm g

theorem width_two (gt : WideForms) (h t : ℕ) (hh : h%2=1) (ht : 2≤t)
    (lt : 2*t<h) (cop : h.gcd t=1) : PD (2*h) (2*t) := by
  rcases branches h t hh ht lt cop with g|⟨a,d,size,ha,hd,odd,cp,s1,s2,s3,s4,s,rest⟩
  · exact g
  have hit : ∃ u v w, Witness a d u v w := by
    rcases rest with solved|large
    · exact solved
    · exact lattice a d ha hd odd cp s1 s2 s3 s4 large
  obtain ⟨u,v,w,e⟩ := hit
  have fr : Frame a d := ⟨ha,hd,odd,s1,s2⟩
  apply stripA hh (by omega) (by omega) lt s.coprime (by omega) s
  rw [size]
  exact blocks gt fr e

end OddHeight
#check OddHeight.width_two
#print axioms OddHeight.blocks
#print axioms OddHeight.width_two
