import OOProject
import OOForms
import OOWitness

namespace OddOdd
open OddHeight OddHeight.Strip ColumnTransfer
set_option maxHeartbeats 3000000

theorem blocks {a d : ℕ} (gt : WideForms) (fr : Guard a d) : PD (2*a+d) a := by
  obtain ⟨u,v,w,wit⟩ := OddOdd.hit fr
  obtain ⟨q,x,_,sep,_,prime⟩ := gt (a+d) (Terms a d)
    (OddOdd.sizes fr) (OddOdd.supports fr) (OddOdd.plain a d) (localTerms fr wit)
  have pick (r : ℕ) : ∃ y : ℕ, r<2*a+d → ∃ i o, Part a d r 0 i o ∧ y=x (i/2)+o := by
    by_cases valid : r<2*a+d
    · obtain ⟨i,o,h⟩ := cover fr.frame r 0 valid (by decide)
      exact ⟨x (i/2)+o,fun _ => ⟨i,o,h,rfl⟩⟩
    · exact ⟨0,fun hr => (valid hr).elim⟩
  let f : ℕ → ℕ := fun r => Classical.choose (pick r)
  have spec (r b : ℕ) (hr : r<2*a+d) (hb : b<2) :
      ∃ i o, Part a d r b i o ∧ f r=x (i/2)+o := by
    obtain ⟨i,o,P,hP⟩ := Classical.choose_spec (pick r) hr
    obtain ⟨j,p,Q⟩ := cover fr.frame r b hr hb
    obtain ⟨eq,off⟩ := sameRow fr.frame P Q rfl
    exact ⟨j,p,Q,by rw [← eq,← off]; exact hP⟩
  have ha := fr.ha
  apply DivisiblePD.of_ok (w:=f) (by omega) (by omega)
  constructor
  · intro r z hr hz eq
    obtain ⟨i,o,P,hP⟩ := spec r 0 hr (by decide)
    obtain ⟨j,p,Q,hQ⟩ := spec z 0 hz (by decide)
    have L := P.bounds fr.frame
    have R := Q.bounds fr.frame
    rcases lt_trichotomy (i/2) (j/2) with l|l|l
    · have := sep _ _ l (by omega); omega
    · exact separate fr.frame P Q l (by rw [l] at hP; omega)
    · have := sep _ _ l (by omega); omega
  · intro r z hr hz step
    obtain ⟨s,t,arc,ht,mv⟩ : ∃ s t, Arc (A a) s t ∧ t<2 ∧
        Move (A a) (2*a+d) s t r 0 z t := by
      rcases step with h|h
      · exact ⟨1,0,.inl ⟨rfl,rfl⟩,by decide,h.imp (fun e => ⟨e,rfl⟩) (fun e => ⟨e,rfl⟩)⟩
      · exact ⟨a,1,.inr ⟨rfl,rfl⟩,by decide,h.imp (fun e => ⟨e,rfl⟩) (fun e => ⟨e,rfl⟩)⟩
    obtain ⟨i,o,P,hP⟩ := spec r 0 hr (by decide)
    obtain ⟨j,p,Q,hQ⟩ := spec z t hz ht
    rw [hP,hQ]
    cases route fr.frame P Q arc mv with
    | inner eq good =>
      rw [eq]
      exact good.shift _
    | outer e no layer =>
      have g := prime _ (.ext P Q arc no layer e)
      rw [canonical_value] at g
      exact Good.symm g

end OddOdd
#print axioms OddOdd.blocks
