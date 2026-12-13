import DEContact

namespace DoubleEven.Frame
variable (f : Frame)

theorem bounds (h : f.Common) {x y z : Int} (a : f.Band x y z) :
    -1 ≤ x ∧ x ≤ f.L ∧ -1 ≤ y ∧ y ≤ f.H := by
  have := h.l2
  have := h.h2
  rcases a with ⟨_,_,_,_,_⟩|⟨_,_,_,_,_⟩ <;> omega

theorem flip {X Y Z : Int} (a : f.Fits X Y Z) : f.Fits (-X) (-Y) (-Z) := by
  intro x y z u v r h1 h2
  have ha := a u v r x y z h2 h1
  rw [show r + -Z - z = -(z+Z-r) by omega,show u + -X-x = -(x+X-u) by omega,
      show v + -Y-y = -(y+Y-v) by omega,ab_sym,ab_sym,ab_sym]
  exact ha

/-- March farther along Q. A one-unit overshoot in the y direction
is harmless because the available period slack is at least two. -/
theorem tail (h : f.Common) {X Y Z p : Int} (hx : X ≤ -f.l) (hy : f.H ≤ Y)
    (a : f.Fits X Y Z) (hp : 0 ≤ p) : f.Fits (X-p*f.l) (Y+p*f.C) (Z+p*f.B) := by
  by_cases hh : p=0
  · simpa [hh] using a
  have lim := f.limits h
  have l2 := h.l2
  have h2 := h.h2
  have hB : -f.l-f.C+2 ≤ f.B ∧ f.B ≤ f.l+f.C-2 := by
    unfold l C B
    omega
  have lo := Int.mul_le_mul_of_nonneg_left hB.1 hp
  have hi := Int.mul_le_mul_of_nonneg_left hB.2 hp
  rw [Int.mul_add,Int.mul_sub,Int.mul_neg] at lo
  rw [Int.mul_sub p (f.l+f.C) 2,Int.mul_add p f.l f.C] at hi
  intro x y z u v r h1 h2
  obtain ⟨l1,r1,b1,t1⟩ := f.bounds h h1
  obtain ⟨l2',r2,b2,t2⟩ := f.bounds h h2
  have hh' := a x y z u v r h1 h2
  have xxx : u+X-x ≤ 0 := by unfold l at hx;omega
  have yyy : -1 ≤ v+Y-y := by omega
  have aq := ab_ge (u+(X-p*f.l)-x)
  have bq := ab_ge (v+(Y+p*f.C)-y)
  have xq := ab_ge (r+Z-z)
  have aq' := ab_ge (r+(Z+p*f.B)-z)
  rw [ab_neg xxx] at hh'
  have yy : ab (v+Y-y) ≤ v+Y-y+2 := by unfold ab;omega
  rcases Int.le_total (r+(Z+p*f.B)-z) 0 with aa|aa
  · rw [ab_neg aa];omega
  · rw [ab_pos aa];omega

theorem down (h : f.Common) {X Y Z p : Int} (hx : f.l ≤ X) (hy : Y ≤ -f.H)
    (a : f.Fits X Y Z) (hp : 0 ≤ p) : f.Fits (X+p*f.l) (Y-p*f.C) (Z-p*f.B) := by
  have hh := f.flip (f.tail (p:=p) h (by omega : -X ≤ -f.l)
    (by omega : f.H ≤ -Y) (f.flip a) hp)
  rw [show -(-X-p*f.l)=X+p*f.l by omega,show -(-Y+p*f.C)=Y-p*f.C by omega,
      show -(-Z+p*f.B)=Z-p*f.B by omega] at hh
  exact hh

def Contact (k p : Int) :=
  f.Fits (k*f.a-p*f.l) (k*f.e+p*f.C) (k*f.A+p*f.B)

theorem same (h : f.Common) (p : Int) : f.Contact 0 p := by
  have hH := h.h2
  unfold Contact
  simp only [Int.zero_mul, Int.zero_sub, Int.zero_add]
  rcases Int.lt_trichotomy p 0 with hh|hh|hh
  · have := f.down (p:=-1-p) h (show f.l ≤ - -f.l by omega)
      (show -f.C ≤ -f.H by unfold C;omega) (f.flip (f.along h)) (by omega)
    rw [Int.sub_mul,Int.sub_mul,Int.sub_mul,Int.neg_mul,Int.neg_mul,Int.neg_mul,
        Int.one_mul,Int.one_mul,Int.one_mul] at this
    refine Eq.mp ?_ this
    congr 1 <;> omega
  · simpa [hh] using f.self h
  · have := f.tail (p:=p-1) h (show -f.l ≤ -f.l by omega)
      (show f.H ≤ f.C by unfold C;omega) (f.along h) (by omega)
    rw [Int.sub_mul,Int.sub_mul,Int.sub_mul,Int.one_mul,Int.one_mul,Int.one_mul] at this
    refine Eq.mp ?_ this
    congr 1 <;> omega

theorem first_far (h : f.Common) (ha : f.First) (X Y : Int)
    (hy : f.H+5 ≤ Y) : f.Fits X Y 3 := by
  intro x y z u v r h1 h2
  have b := f.bounds h h1
  have c := f.bounds h h2
  apply rect
  intro mx my ax bx ay by'
  have ht := ha.valT
  have hH := h.h2
  rcases h1 with ⟨x0,x1,y0,y1,hz⟩|⟨x0,x1,y0,y1,hz⟩ <;>
    rcases h2 with ⟨u0,u1,v0,v1,hr⟩|⟨u0,u1,v0,v1,hr⟩
  · have := ha.flat y y0 y1
    have := ha.flat v v0 v1
    omega
  · have := ha.flat y y0 y1
    have := f.rangeT h u0 u1
    omega
  · have := f.rangeT h x0 x1
    have := ha.flat v v0 v1
    omega
  · have := f.rangeT h x0 x1
    have := f.rangeT h u0 u1
    omega

theorem neighbor (hv : f.Valid) (hl : f.L%2=0) (hw : f.w%2=1) (p : Int) :
    f.Contact 1 p := by
  obtain ⟨h,hm⟩ := hv
  have hL := h.l2
  have hH := h.h2
  have hw1 := h.w1
  have he := h.sign
  unfold Contact
  simp only [Int.one_mul]
  by_cases hn : p ≤ -1
  · have base : f.Fits (f.a+f.l) (f.e-f.C) (f.A-f.B) := by
      rcases hm with hh | hh | hh
      · exact f.first_neg h hh
      · exact f.second_neg h hh
      · exact f.unitcase_neg h hh
    have := f.down (p:=-1-p) h (by unfold a l;omega : f.l ≤ f.a+f.l)
      (by unfold C;omega : f.e-f.C ≤ -f.H) base (by omega)
    refine Eq.mp ?_ this
    congr 1 <;> grind only
  by_cases h0 : p=0
  · simp only [h0,Int.zero_mul,Int.sub_zero,Int.add_zero]
    rcases hm with hh | hh | hh
    · exact f.first_0 h hh
    · exact f.second_0 h hh
    · exact f.unitcase_0 h hh
  by_cases h1 : p=1
  · rw [h1]
    rcases hm with hh | hh | hh
    · exact f.first_1 h hh
    · exact f.second_1 h hh
    · exact f.unitcase_1 h hh
  by_cases h2 : p=2
  · rw [h2]
    rcases hm with hh | hh | hh
    · exact f.first_2 hl hw h hh
    · exact f.second_2 h hh
    · exact f.unitcase_2 h hh
  have hp : 3 ≤ p := by omega
  have hc := Int.mul_le_mul_of_nonneg_right hp (show 0 ≤ f.C by unfold C;omega)
  have hy : f.H+5 ≤ f.e+p*f.C := by unfold C at *;omega
  rcases hm with first|other
  · have hB : f.B=0 := by unfold B;rw [first.valS,first.valT];decide
    have hA : f.A=3 := by unfold A;rw [first.valD,hB];decide
    rw [hA,hB,Int.mul_zero,Int.add_zero]
    exact f.first_far h first _ _ hy
  have hwL : f.w ≤ f.l := by
    unfold l
    rcases other with hi|hi
    · have := hi.hi
      omega
    · have := hi.w
      omega
  have base : f.Fits (f.a-3*f.l) (f.e+3*f.C) (f.A+3*f.B) := by
    rcases other with hi|hi
    · exact f.second_3 h hi
    · exact f.unitcase_3 h hi
  have := f.tail (p:=p-3) h (by unfold a l;unfold l at hwL;omega : f.a-3*f.l ≤ -f.l)
    (by unfold C;omega : f.H ≤ f.e+3*f.C) base (by omega)
  refine Eq.mp ?_ this
  congr 1 <;> grind only

end DoubleEven.Frame
