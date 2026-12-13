import DEData
namespace DoubleEven

theorem Chart.shape {n a : Int} {f : Frame} (c : Chart n a f) :
    Shape n a f.H f.L f.w f.e :=
  ⟨c.valid.1.h2, c.evenH, by have := c.valid.1.l2; omega, c.evenL, c.valid.1.w1,
    c.oddW, c.valid.1.sign, c.dim, c.size⟩

theorem Chart.unit_size {n a : Int} {f : Frame} (c : Chart n a f) (hw : f.w=1)
    (ha : 8 ≤ a) : 8*a-1 ≤ n := by
  have := c.shape.xsize
  have he : 8 ≤ f.H+1+f.e := by
    rcases c.spec with h|⟨_,⟨_,_,_,_⟩|⟨_,_,_,_⟩⟩ <;> omega
  have := Int.mul_le_mul_of_nonneg_right he (show 0 ≤ a by omega)
  have := c.valid.1.sign
  rw [hw] at *
  omega

theorem Hyp.no_rel {n a b : Int} (h : Hyp n a b) {x y q : Int}
    (rel : x+y*a=q*n) (short : ab x + ab y ≤ 5) : x=0 ∧ y=0 := by
  have hn:=h.npos;have ha:=h.low;have hb:=h.order;have hi:=h.high;have ho:=h.no
  have ea:=h.ae
  unfold ab at short
  have aux : ∀ X Y Q : Int, 0 ≤ Y → ab X+Y ≤ 5 → X+Y*a=Q*n → X=0 ∧ Y=0 := by
    intro X Y Q hy hxy eq
    unfold ab at hxy
    by_cases h0 : X=0
    · obtain ⟨r,hr|hr⟩ := h.reciprocal (x:=Y) (y:=Q) (d:=0) (by omega)
      · rw [Int.zero_mul] at hr
        have := tiny (by omega) (by omega) hr;omega
      · rw [Int.zero_mul] at hr
        have := tiny (by omega) (by omega) hr;omega
    have y4 : Y ≤ 4 := by omega
    have y0 := Int.mul_nonneg hy (show 0 ≤ a by omega)
    have ym := Int.mul_le_mul_of_nonneg_right y4 (show 0 ≤ a by omega)
    by_cases h2 : Y ≤ 2
    · have := Int.mul_le_mul_of_nonneg_right h2 (show 0 ≤ a by omega)
      have he : X+Y*a=0 := by
        by_cases yy : Y=0
        · rw [yy,Int.zero_mul] at eq
          rw [yy,Int.zero_mul]
          exact tiny (by omega) (by omega) eq
        · exact tiny (by omega) (by omega) eq
      by_cases yy : Y=0
      · rw [yy,Int.zero_mul] at he;omega
      have := Int.mul_le_mul_of_nonneg_right (show 1 ≤ Y by omega) (show 0 ≤ a by omega)
      omega
    have l3 := Int.mul_le_mul_of_nonneg_right (show 3 ≤ Y by omega) (show 0 ≤ a by omega)
    have q1 : Q=1 := by
      by_cases low : Q ≤ 0
      · have := Int.mul_le_mul_of_nonneg_right low (show 0 ≤ n by omega)
        rw [Int.zero_mul] at this;omega
      by_cases high : 2 ≤ Q
      · have := Int.mul_le_mul_of_nonneg_right high (show 0 ≤ n by omega)
        omega
      omega
    rw [q1,Int.one_mul] at eq
    have ye : (Y*a)%2=0 := by
      have : Y*a=2*(Y*(a/2)) := by
        calc
          Y*a=Y*(2*(a/2)) := congrArg (Y * ·) (by omega)
          _ = _ := by grind only
      omega
    have := h.unique (x:=Y) (y:=1) (by omega) (by omega) (by omega)
    omega
  rcases Int.le_total 0 y with hh|hh
  · exact aux x y q hh (by unfold ab;omega) rel
  · have := aux (-x) (-y) (-q) (by omega) (by unfold ab;omega) (by grind only)
    omega

theorem long_rel {n a x y q : Int} (han : 8 ≤ a) (hn : 8*a-1 ≤ n)
    (rel : x+y*a=q*n) (short : ab x + ab y ≤ 7) : x=0 ∧ y=0 := by
  unfold ab at short
  have p : 0 ≤ a := by omega
  have hi := Int.mul_le_mul_of_nonneg_right (show y ≤ 7 by omega) p
  have lo := Int.mul_le_mul_of_nonneg_right (show -7 ≤ y by omega) p
  have eq : x+y*a=0 := by
    have ha : -n < x+y*a ∧ x+y*a < n := by
      by_cases xx : x=0
      · omega
      have := Int.mul_le_mul_of_nonneg_right (show y ≤ 6 by omega) p
      have := Int.mul_le_mul_of_nonneg_right (show -6 ≤ y by omega) p
      omega
    exact tiny (by omega) ha rel
  rcases Int.lt_trichotomy y 0 with h|h|h
  · have := Int.mul_le_mul_of_nonneg_right (show y ≤ -1 by omega) p
    omega
  · rw [h,Int.zero_mul] at eq;omega
  · have := Int.mul_le_mul_of_nonneg_right (show 1 ≤ y by omega) p
    omega

namespace Frame
variable (f : Frame)

abbrev PX (k p : Int) := k*f.a-p*f.l
abbrev PY (k p : Int) := k*f.e+p*f.C

/-- The native cyclic coordinate, reflected in one of the two cases. -/
def rep (n : Int) (x y : Int) := (x-f.e*f.a*y)%n

theorem rep_mod {n x y u v : Int} :
    f.rep n u v=f.rep n x y ↔ ∃ q, u-x+(-(f.e*(v-y)))*f.a=q*n := by
  unfold rep
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero,← Int.dvd_iff_emod_eq_zero]
  constructor
  · intro h
    obtain ⟨q,hq⟩ := h
    exact ⟨q,by grind only⟩
  · intro h
    obtain ⟨q,hq⟩ := h
    exact ⟨q,by grind only⟩

theorem period {n a : Int} (c : Chart n a f) {x y u v : Int} :
    f.rep n u v=f.rep n x y ↔ ∃ k p, u=x+f.PX k p ∧ v=y+f.PY k p := by
  have hn : n=f.C*f.a+f.e*f.l := by rw [← c.dim];exact c.size
  rw [f.rep_mod]
  unfold PX PY
  constructor
  · intro h
    obtain ⟨q,hq⟩ := h
    refine ⟨f.e*(v-y)+q*f.C,-f.e*q,?_,?_⟩
    · grind only
    · rcases c.valid.1.sign with he|he <;> rw [he] <;> grind only
  · intro h
    obtain ⟨k,p,hk,hp⟩ := h
    refine ⟨-f.e*p,?_⟩
    rw [hk,hp,hn]
    rcases c.valid.1.sign with he|he <;> rw [he] <;> grind only

theorem sep {n a b : Int} (h : Hyp n a b) (c : Chart n a f)
    {x y u v : Int} (eq : f.rep n u v=f.rep n x y)
    (dist : ab (u-x)+ab (v-y) ≤ 5 ∨
       f.w=1 ∧ ab (u-x)+ab (v-y) ≤ 7) : u=x ∧ v=y := by
  obtain ⟨q,hq⟩ := f.rep_mod.mp eq
  rw [← c.dim] at hq
  have s : ab (-(f.e*(v-y))) = ab (v-y) := by
    rcases c.valid.1.sign with he|he <;> rw [he] <;> unfold ab <;> omega
  have hh : u-x=0 ∧ -(f.e*(v-y))=0 := by
    rcases dist with d|⟨hw,d⟩
    · exact h.no_rel hq (by rw [s];exact d)
    · exact long_rel h.low (c.unit_size hw h.low) hq (by rw [s];exact d)
  rcases c.valid.1.sign with he|he <;> rw [he] at hh <;> omega

theorem rep_add {n x y u v : Int} (eq : f.rep n x y=f.rep n u v) (i j : Int) :
    f.rep n (x+i) (y+j)=f.rep n (u+i) (v+j) := by
  obtain ⟨q,h⟩ := f.rep_mod.mp eq
  exact f.rep_mod.mpr ⟨q,by grind only⟩

theorem origin_rep (n x y : Int) : f.rep n (f.rep n x y) 0=f.rep n x y := by
  simp [rep]

end Frame
end DoubleEven
