import OHBlocks

namespace OddOdd
open OddHeight

structure Guard (a d : ℕ) : Prop where
  ha : 5 ≤ a
  hd : 5 ≤ d
  oa : a%2=1
  od : d%2=1
  apart : a+3<d ∨ d+3<a
  first : 2*a+2<d ∨ d+2<2*a
  second : a+2<2*d ∨ 2*d+2<a

variable {a d i j z k u v w b : ℕ}

lemma Guard.frame (fr : Guard a d) : Frame a d := by
  obtain ⟨ha,hd,_,od,apart,first,_⟩ := fr
  exact ⟨by omega,hd,od,by omega,by omega⟩

/-- Project the two original layer indices to a single common variable. -/
def Edge (a d i j z k : ℕ) : Prop :=
  ∃ x y, Link a d x y z k ∧ x/2=i ∧ y/2=j

theorem Edge.range (fr : Guard a d) (e : Edge a d i j z k) :
    i≠j ∧ (1 ≤ i ∨ 1 ≤ j) ∧ k<2 := by
  have := fr.ha
  have := fr.hd
  obtain ⟨x,y,h,rfl,rfl⟩ := e
  cases h <;> omega

set_option maxHeartbeats 48000000
set_option maxRecDepth 8192

/-- Also check reversed supports, including the new identifications at corner 0. -/
theorem Edge.support (fr : Guard a d) (e : Edge a d i j z k) (f : Edge a d u v w b)
    (eq : i=u ∧ j=v ∨ i=v ∧ j=u) : i=u ∧ j=v ∧ z=w := by
  obtain ⟨ha,hd,_,_,apart,first,second⟩ := fr
  obtain ⟨x,y,h,rfl,rfl⟩ := e
  obtain ⟨x',y',h',rfl,rfl⟩ := f
  cases h <;> cases h' <;> omega

theorem Edge.outgoing (fr : Guard a d) (e : Edge a d i j z k) (f : Edge a d u v w b)
    (sm : i=u) (eq : k=b) (big : 1 ≤ i) : j=v ∧ z=w := by
  have := fr.ha
  have := fr.hd
  obtain ⟨x,y,h,rfl,rfl⟩ := e
  obtain ⟨x',y',h',rfl,rfl⟩ := f
  cases h <;> cases h' <;> omega

theorem Edge.incoming (fr : Guard a d) (e : Edge a d i j z k) (f : Edge a d u v w b)
    (sm : j=v) (eq : k=b) (big : 1 ≤ j) : i=u ∧ z=w := by
  have := fr.ha
  have := fr.hd
  obtain ⟨x,y,h,rfl,rfl⟩ := e
  obtain ⟨x',y',h',rfl,rfl⟩ := f
  cases h <;> cases h' <;> omega

end OddOdd
#print axioms OddOdd.Edge.support
#print axioms OddOdd.Edge.outgoing
#print axioms OddOdd.Edge.incoming
