import OHFloor
import OHBlocks
namespace OddHeight
open Strip
set_option maxHeartbeats 3600000
variable {a d u v w r b i o z c j p s t : ℕ}

def shade2 (a d i : ℕ) :=
  (if i<2 then 0 else if i/2<a then a+d+i/2 else i/2) + 1 +
    (if i%2=0 then 0 else a+1)

def point2 (a r b : ℕ) := r+(if b=0 then 0 else a+1)

theorem color2 (fr : Frame a d) (P : Part a d r b i o) :
    (shade2 a d i+o)%2=point2 a r b%2 := by
  have := fr.ha
  have := fr.hd
  have := fr.odd
  cases P <;> unfold shade2 point2 <;> split_ifs <;> omega

theorem avoids2 (fr : Frame a d) (P : Part a d r b i o) (Q : Part a d z c j p)
    (arc : Arc (A a) s t) (e : r+s=z) (f : c=(b+t)%2) :
    ¬ (shade2 a d j+p) ≡ (shade2 a d i+o) [MOD 2] := by
  unfold Nat.ModEq
  rw [color2 fr P,color2 fr Q]
  have := (P.bounds fr).2.1
  have := (Q.bounds fr).2.1
  change s=1 ∧ t=0 ∨ s=a ∧ t=1 at arc
  unfold point2
  split_ifs <;> omega

def shade3 (a d u v i : ℕ) :=
  if i<2 then 1 else if i/2<a then level (a+d) u v (a+d+i/2)
    else level (a+d) u v (i/2)

lemma shade3_d (_ha : 4≤a) (j c : ℕ) (hc : c<2) (lo : 1≤j) (hi : j+2≤a) :
    shade3 a d u v (2*j+c)=level (a+d) u v (a+d+j) := by
  unfold shade3
  rw [ite_eq_right (by omega),ite_eq_left (by omega),show (2*j+c)/2=j by omega]

theorem color3 (fr : Frame a d) (hit : Witness a d u v w) (P : Part a d r b i o) :
    (shade3 a d u v i+o)%3=(2+level (a+d) u v r)%3 := by
  have ha := fr.ha
  have hd := fr.hd
  have um := hit.2.2.2.1
  have sm (b : ℕ) (hb : b<2) : shade3 a d u v b=1 := by
    unfold shade3
    rw [ite_eq_left hb]
  have zero := level_zero hit
  have m : level (a+d) u v (a+d)=u := by simpa [zero] using level_shift hit 0
  cases P with
  | m1 b hb => rw [sm _ hb]; have := level_m1 hit; omega
  | h1 b hb =>
    rw [sm _ hb,show 2*a+d-1=a+d+(a-1) by omega,level_shift hit,level_a1 ha hit]
    omega
  | a1 b hb => rw [sm _ hb,level_a1 ha hit];omega
  | m0 b hb => rw [sm _ hb,m];omega
  | h0 b hb => rw [sm _ hb,zero]
  | a0 b hb => rw [sm _ hb,level_a0 hit];omega
  | up j c hc lo hi => rw [shade3_d ha _ _ hc lo hi];omega
  | dn j c hc lo hi => rw [shade3_d ha _ _ hc lo hi,level_shift hit];omega
  | mid j c hc lo hi =>
    unfold shade3
    rw [ite_eq_right (by omega),ite_eq_right (by omega),show (2*r+b)/2=r by omega]
    omega

theorem avoids3 (fr : Frame a d) (hit : Witness a d u v w)
    (P : Part a d r b i o) (Q : Part a d z c j p)
    (arc : Arc (A a) s t) (e : r+s=z) :
    ¬ (shade3 a d u v j+p) ≡ (shade3 a d u v i+o) [MOD 3] := by
  unfold Nat.ModEq
  rw [color3 fr hit P,color3 fr hit Q,← e]
  change s=1 ∧ t=0 ∨ s=a ∧ t=1 at arc
  have := level_jump hit r s (by omega)
  omega

end OddHeight
#print axioms OddHeight.avoids2
#print axioms OddHeight.avoids3
