import DESeats
namespace DoubleEven

/-- Once two endpoint rectangles lift together, any two contacts have the
same direction. The premises exclude four possible cross-overlaps. -/
theorem rectangle_contact {i j k l x y : Int}
    (a : ab i+ab j=1) (b : ab k+ab l=1)
    (p : ¬(Between 0 i x ∧ Between 0 j y))
    (q : ¬(Between 0 (x+k) x ∧ Between 0 (y+l) y))
    (s : ¬(Between i 0 (x+k) ∧ Between j 0 (y+l)))
    (t : ¬(Between i x (x+k) ∧ Between j y (y+l))) : i=k ∧ j=l := by
  unfold ab at a b
  unfold Between at *
  omega

namespace Frame
variable (f : Frame) {n a b : Int}

theorem unequal_l (h : Hyp n a b) (c : Chart n a f) : f.a≠2*f.l := by
  intro he
  have := c.valid.1.l2
  have hl : 3 ≤ f.l := by unfold l; omega
  have ha := c.dim
  have hn := c.size
  rw [he] at ha
  rw [ha] at hn
  obtain ⟨q,hq|hq⟩ := h.inv
  · have eq : 1=(2*b-q*(2*f.C+f.e))*f.l := by grind only
    have := tiny (by omega) (by omega) eq
    omega
  · have eq : -1=(2*b-q*(2*f.C+f.e))*f.l := by grind only
    have := tiny (by omega) (by omega) eq
    omega

theorem apart (h : Hyp n a b) (c : Chart n a f) {x y u v i j : Int}
    (s : f.Seat 0 x y) (t : f.Seat 1 u v) (a1 : ab i+ab j=1)
    (eq : f.rep n u v=f.rep n (x+i) (y+j)) : False := by
  have hh := c.valid.1.h2
  have hl := c.valid.1.l2
  have hL : 3 ≤ f.l := by unfold l;omega
  have hb : 5 ≤ f.w ∧ -1 ≤ x ∧ x ≤ 0 ∧ -1 ≤ y ∧ y ≤ 0 ∧
      -1 ≤ u ∧ u ≤ 0 ∧ f.H ≤ v ∧ v ≤ f.H+1 := by
    unfold Seat at s t;omega
  obtain ⟨k,p,hx,hy⟩ := (f.period c).mp eq
  unfold ab at a1
  have xp : -2 ≤ f.PX k p ∧ f.PX k p ≤ 2 := by omega
  have yp : f.H-1 ≤ f.PY k p ∧ f.PY k p ≤ f.H+3 := by omega
  rcases Int.lt_trichotomy k 0 with neg|zero|pos
  · have negx : f.PX (-k) (-p)= -f.PX k p := by unfold PX;grind only
    have negy : f.PY (-k) (-p)= -f.PY k p := by unfold PY;grind only
    have := f.positive_lattice c.valid.1 (-k) (-p) (by omega) (by omega)
    omega
  · subst k
    simp only [PX,Int.zero_mul,Int.zero_sub] at xp
    have hh' := tiny (show 0 < f.l by omega)
      (show -f.l < p*f.l ∧ p*f.l < f.l by omega) (rfl : p*f.l=p*f.l)
    have he : p=0 := (Int.mul_eq_mul_right_iff (by omega : f.l≠0)).mp
      (by rw [Int.zero_mul];exact hh')
    subst p
    simp only [PY,Int.zero_mul] at yp
    omega
  · have := f.positive_lattice c.valid.1 k p pos (by omega)
    have hp : k+1 ≤ p ∧ f.H=2 ∧ f.PY k p=5 ∧ i=0 := by omega
    have hk : k=1 ∧ p=2 := by
      have eqy := hp.2.2.1
      unfold PY C at eqy
      rw [hp.2.1] at eqy
      rcases c.valid.1.sign with he|he <;> rw [he] at eqy <;> omega
    have heven : f.a%2=0 := by rw [←c.dim]; exact h.ae
    unfold PX at hx
    rw [hk.1,hk.2,Int.one_mul] at hx
    exact f.unequal_l h c (by omega)

theorem small_side (h : Hyp n a b) (c : Chart n a f) {x y u v i j d g : Int}
    (s : f.Seat d x y) (t : f.Seat g u v) (ne : d≠g) (a1 : ab i+ab j=1)
    (eq : f.rep n u v=f.rep n (x+i) (y+j)) : 2 ≤ d ∨ 2 ≤ g := by
  have := f.seat_idx c.valid.1 s
  have := f.seat_idx c.valid.1 t
  by_cases hh : 2 ≤ d ∨ 2 ≤ g
  · exact hh
  have : d=0 ∧ g=1 ∨ g=0 ∧ d=1 := by omega
  rcases this with he|he
  · rcases he with ⟨rfl,rfl⟩
    exact False.elim (f.apart h c s t a1 eq)
  · rcases he with ⟨rfl,rfl⟩
    have rev := f.rep_add eq (-i) (-j)
    rw [show x+i+ -i=x by omega,show y+j+ -j=y by omega] at rev
    exact False.elim (f.apart h c t s (by rw [ab_sym,ab_sym];exact a1) rev.symm)

end Frame
end DoubleEven
