import OHFinite

namespace OddHeight
open ColumnTransfer Strip
set_option maxHeartbeats 2400000

structure Frame (a d : ℕ) : Prop where
  ha : 4≤a
  hd : 5≤d
  odd : d%2=1
  sep : a+1<d ∨ d+1<a
  sep' : 2*a+1<d ∨ d+1<2*a

/- Block codes 0,1 are the corners. 2*j+c codes a doubleton or singleton;
   their ranges of j are disjoint. All offsets have been translated by +5. -/
inductive Part (a d : ℕ) : ℕ → ℕ → ℕ → ℕ → Prop where
  | m1 (b : ℕ) (hb : b<2) : Part a d (a+d-1) (1-b) b 16
  | h1 (b : ℕ) (hb : b<2) : Part a d (2*a+d-1) b b 9
  | a1 (b : ℕ) (hb : b<2) : Part a d (a-1) (1-b) b 11
  | m0 (b : ℕ) (hb : b<2) : Part a d (a+d) (1-b) b 5
  | h0 (b : ℕ) (hb : b<2) : Part a d 0 b b 7
  | a0 (b : ℕ) (hb : b<2) : Part a d a (1-b) b 0
  | up (j c : ℕ) (hc : c<2) (lo : 1≤j) (hi : j+2≤a) :
      Part a d (a+d+j) c (2*j+c) 5
  | dn (j c : ℕ) (hc : c<2) (lo : 1≤j) (hi : j+2≤a) :
      Part a d j (1-c) (2*j+c) 7
  | mid (j c : ℕ) (hc : c<2) (lo : a+1≤j) (hi : j+2≤a+d) :
      Part a d j c (2*j+c) 5

variable {a d r b i o z c j p : ℕ}

lemma Part.bounds (fr : Frame a d) (s : Part a d r b i o) :
    r<2*a+d ∧ b<2 ∧ i<2*(a+d) ∧ o≤16 := by
  have := fr.ha
  have := fr.hd
  cases s <;> omega

lemma Part.separate (fr : Frame a d) (s : Part a d r b i o)
    (t : Part a d z c j p) (same : i=j) (delta : o=p) : r=z ∧ b=c := by
  have := fr.ha
  have := fr.hd
  cases s <;> cases t <;> omega

lemma cover (fr : Frame a d) (r b : ℕ) (hr : r<2*a+d) (hb : b<2) :
    ∃ i o, Part a d r b i o := by
  have := fr.ha
  have := fr.hd
  have inv : b=1-(1-b) := by omega
  by_cases e : r=0
  · rw [e]; exact ⟨_,_,.h0 b hb⟩
  by_cases e : r+2≤a
  · rw [inv]; exact ⟨_,_,.dn r (1-b) (by omega) (by omega) e⟩
  by_cases e : r=a-1
  · rw [e,inv]; exact ⟨_,_,.a1 (1-b) (by omega)⟩
  by_cases e : r=a
  · rw [e,inv]; exact ⟨_,_,.a0 (1-b) (by omega)⟩
  by_cases e : r+2≤a+d
  · exact ⟨_,_,.mid r b hb (by omega) e⟩
  by_cases e : r=a+d-1
  · rw [e,inv]; exact ⟨_,_,.m1 (1-b) (by omega)⟩
  by_cases e : r=a+d
  · rw [e,inv]; exact ⟨_,_,.m0 (1-b) (by omega)⟩
  by_cases e : r=2*a+d-1
  · rw [e]; exact ⟨_,_,.h1 b hb⟩
  let k := r-(a+d)
  have e' : r=a+d+k := by unfold k; omega
  have low : 1≤k := by omega
  have high : k+2≤a := by omega
  rw [e']
  exact ⟨_,_,.up k b hb low high⟩

/- The relation records the direction of an external edge and 16 plus
   its signed offset difference. k=0 means row 1; k=1 means row a. -/
inductive Link (a d : ℕ) : ℕ → ℕ → ℕ → ℕ → Prop where
  | ld0 (c : ℕ) (hc : c<2) : Link a d (1-c) (2+c) 16 0
  | ldd (j c : ℕ) (hc : c<2) (lo : 1≤j) (hi : j+3≤a) :
      Link a d (2*j+c) (2*(j+1)+c) 16 0
  | ld1 (c : ℕ) (hc : c<2) : Link a d (2*(a-2)+c) c 20 0
  | ls0 (c : ℕ) (hc : c<2) : Link a d (1-c) (2*(a+1)+c) 21 0
  | lss (j c : ℕ) (hc : c<2) (lo : a+1≤j) (hi : j+3≤a+d) :
      Link a d (2*j+c) (2*(j+1)+c) 16 0
  | ls1 (c : ℕ) (hc : c<2) : Link a d (2*(a+d-2)+c) (1-c) 27 0
  | ds (j c : ℕ) (hc : c<2) (lo : 1≤j) (hi : j+2≤a) (end' : j+2≤d) :
      Link a d (2*j+c) (2*(j+a)+c) 14 1
  | dd (j c : ℕ) (hc : c<2) (lo : d+1≤j) (hi : j+2≤a) :
      Link a d (2*j+c) (2*(j-d)+c) 14 1
  | ss (j c : ℕ) (hc : c<2) (lo : a+1≤j) (hi : j+2≤d) :
      Link a d (2*j+(1-c)) (2*(j+a)+c) 16 1
  | sd (j c : ℕ) (hc : c<2) (lo : a+1≤j) (lo' : d+1≤j) (hi : j+2≤a+d) :
      Link a d (2*j+(1-c)) (2*(j-d)+c) 16 1
  | db1 (c : ℕ) (hc : c<2) (eq : d+1≤a) : Link a d (2*(d-1)+c) (1-c) 25 1
  | db0 (c : ℕ) (hc : c<2) (eq : d+2≤a) : Link a d (2*d+c) (1-c) 14 1
  | sb1 (c : ℕ) (hc : c<2) (eq : a+2≤d) : Link a d (2*(d-1)+(1-c)) (1-c) 27 1
  | sb0 (c : ℕ) (hc : c<2) (eq : a+1≤d) : Link a d (2*d+(1-c)) (1-c) 16 1
  | b1s (c : ℕ) (hc : c<2) (eq : a+1≤d) : Link a d c (2*(2*a-1)+c) 10 1
  | b0s (c : ℕ) (hc : c<2) (eq : a+2≤d) : Link a d c (2*(2*a)+c) 21 1
  | b1d (c : ℕ) (hc : c<2) (eq : d+2≤a) : Link a d c (2*(a-1-d)+c) 10 1
  | b0d (c : ℕ) (hc : c<2) (eq : d+1≤a) : Link a d c (2*(a-d)+c) 21 1

end OddHeight
#print axioms OddHeight.cover
#print axioms OddHeight.Part.separate
