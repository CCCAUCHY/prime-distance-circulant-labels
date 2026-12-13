import DEColor

namespace DoubleEven.Frame
variable (f : Frame) {n a : Int}

/-- Ranks 0 and 1 are kept for the corner squares. In the unit
case only rank 0 is used. Later ranks encode ordinary dominoes. -/
def Seat (b x y : Int) : Prop :=
  (5 ≤ f.w ∧ -1 ≤ x ∧ x ≤ 0 ∧
    ((b=0 ∧ -1 ≤ y ∧ y ≤ 0) ∨ (b=1 ∧ f.H ≤ y ∧ y ≤ f.H+1))) ∨
  (f.w=1 ∧ b=0 ∧ -2 ≤ x ∧ x ≤ 0 ∧
    ((f.e=1 ∧ -2 ≤ y ∧ y ≤ 0) ∨ (f.e= -1 ∧ -1 ≤ y ∧ y ≤ 1))) ∨
  (b=2+y ∧ -1 ≤ x ∧ x ≤ 0 ∧ 1 ≤ y ∧ y < f.H ∧
    (5 ≤ f.w ∨ f.e=1 ∨ (2 ≤ y ∧ y ≤ f.H-2))) ∨
  (b=2+f.H+x ∧ 1 ≤ x ∧ x < f.L ∧ -1 ≤ y ∧ y ≤ 0)

abbrev start : Int := 2+f.H+f.L

theorem seat_idx {b x y : Int} (h : f.Common) (s : f.Seat b x y) :
    0 ≤ b ∧ b < f.start := by
  have := h.h2;have := h.l2
  unfold Seat at s
  unfold start;omega

theorem seat_key {b b' x y : Int} (h : f.Common) (s : f.Seat b x y) (t : f.Seat b' x y) :
    b=b' := by
  have := h.h2
  unfold Seat at s t
  omega

theorem box {b x y u v i j : Int} (h : f.Common)
    (s : f.Seat b x y) (t : f.Seat b u v)
    (c : Between x i u) (d : Between y j v) : f.Seat b i j := by
  have := h.h2
  unfold Seat at *
  unfold Between at c d
  rcases s with s|s|s|s
  · left;omega
  · right;left;omega
  · right;right;left;omega
  · right;right;right;omega

theorem diam {b x y u v : Int} (h : f.Common)
    (s : f.Seat b x y) (t : f.Seat b u v) :
    (b ≥ 2 ∧ ab (u-x)+ab (v-y) ≤ 1) ∨
    (b < 2 ∧ (ab (u-x)+ab (v-y) ≤ 2 ∨ f.w=1 ∧ ab (u-x)+ab (v-y) ≤ 4)) := by
  have := h.h2
  unfold Seat at s t
  rcases s with s|s|s|s
  · right;refine ⟨by omega, Or.inl ?_⟩;unfold ab;omega
  · right;refine ⟨by omega, Or.inr ⟨by omega,?_⟩⟩;unfold ab;omega
  · left;unfold ab;omega
  · left;unfold ab;omega

theorem seat_extent {b x y : Int} (c : Chart n a f) (s : f.Seat b x y) :
    -2 ≤ x ∧ x < f.L ∧ -2 ≤ y ∧ y ≤ f.C ∧ (0 < x → -1 ≤ y ∧ y ≤ 0) ∧
    (5 ≤ f.w → -1 ≤ x ∧ -1 ≤ y) ∧ (f.w=1 → y ≤ f.H-1 ∧
       (f.e= -1 → -1 ≤ y ∧ y ≤ f.H-2)) := by
  have := c.valid.1.h2;have := c.valid.1.l2
  have spec : 5 ≤ f.w ∨ f.w=1 ∧ 6 ≤ f.H := by
    rcases c.spec with h|⟨_,⟨_,_,_,_⟩|⟨_,_,_,_⟩⟩ <;> omega
  unfold Seat at s
  unfold C;omega

/-- If k≥1 and the horizontal gap fits in l, then p≥k.
An extra Q implies vertical gap at least 2H+1. -/
theorem positive_lattice (h : f.Common) (k p : Int) (hk : 0 < k) (dx : f.PX k p ≤ f.l) :
    (p=k ∧ f.w ≤ f.PX k p ∧ f.H ≤ f.PY k p ∧
      (f.e=1 → f.H+2 ≤ f.PY k p)) ∨
    (k+1 ≤ p ∧ 2*f.H+1 ≤ f.PY k p) := by
  have hl:=h.l2;have hh:=h.h2;have hw:=h.w1
  have al : f.a=f.l+f.w := rfl
  have kl:=Int.mul_le_mul_of_nonneg_right (show 1 ≤ k by omega) (show 0 ≤ f.w by omega)
  rw [Int.one_mul] at kl
  unfold PX at *
  rw [al,Int.mul_add] at dx ⊢
  have lp : k ≤ p := by
    by_cases hs : p < k
    · have := Int.mul_le_mul_of_nonneg_right (show p+1 ≤ k by omega)
        (show 0 ≤ f.l by unfold l;omega)
      rw [Int.add_mul,Int.one_mul] at this
      omega
    omega
  have kH:= Int.mul_le_mul_of_nonneg_right (show 1 ≤ k by omega) (show 0 ≤ f.H by omega)
  rw [Int.one_mul] at kH
  unfold PY C
  by_cases e : p=k
  · left
    subst p
    rw [Int.mul_add k f.H,Int.mul_one]
    rcases h.sign with he|he <;> rw [he] <;> omega
  right
  have := Int.mul_le_mul_of_nonneg_right (show k+1 ≤ p by omega) (show 0 ≤ f.H+1 by omega)
  rw [Int.add_mul,Int.one_mul, Int.mul_add k f.H,Int.mul_one] at this
  rcases h.sign with he|he <;> rw [he] <;> omega

theorem disjoint_right {b d x y u v k p : Int} (c : Chart n a f)
    (s : f.Seat b x y) (t : f.Seat d u v)
    (hx : u=x+f.PX k p) (hy : v=y+f.PY k p) : k ≤ 0 := by
  have hh := c.valid.1.h2
  obtain ⟨x1,x2,y1,y2,xx,reg,sp⟩ := f.seat_extent c s
  obtain ⟨u1,u2,v1,v2,uu,reg',sp'⟩ := f.seat_extent c t
  by_cases hk : 0<k
  · have hlat := f.positive_lattice c.valid.1 k p hk (by unfold l;omega)
    unfold C at y2 v2
    rcases c.spec with h|⟨hw,⟨he,_,_,_⟩|⟨he,_,_,_⟩⟩ <;> omega
  omega

theorem seat_inj {b d x y u v : Int} (c : Chart n a f)
    (s : f.Seat b x y) (t : f.Seat d u v)
    (eq : f.rep n x y=f.rep n u v) : b=d ∧ x=u ∧ y=v := by
  obtain ⟨k,p,hx,hy⟩ := (f.period c).mp eq
  have kk := f.disjoint_right c t s hx hy
  have kr := f.disjoint_right (k:=-k) (p:=-p) c s t
    (by unfold PX at *;grind only) (by unfold PY at *;grind only)
  have hk : k=0 := by omega
  subst k
  simp only [PX,PY,Int.zero_mul,Int.zero_sub,Int.zero_add] at hx hy
  obtain ⟨x1,x2,y1,y2,xx,reg,sp⟩ := f.seat_extent c s
  obtain ⟨u1,u2,v1,v2,uu,reg',sp'⟩ := f.seat_extent c t
  have hl:=c.valid.1.l2;have hh:=c.valid.1.h2
  have hp : p=0 := by
    unfold l at hx
    unfold C at hy y2 v2
    rcases Int.lt_trichotomy p 0 with neg|zero|pos
    · have := Int.mul_le_mul_of_nonneg_right (show p ≤ -1 by omega) (show 0 ≤ f.L+1 by omega)
      have := Int.mul_le_mul_of_nonneg_right (show p ≤ -1 by omega) (show 0 ≤ f.H+1 by omega)
      rcases c.spec with h|⟨hw,_⟩ <;> omega
    · exact zero
    · have := Int.mul_le_mul_of_nonneg_right (show 1 ≤ p by omega) (show 0 ≤ f.L+1 by omega)
      have := Int.mul_le_mul_of_nonneg_right (show 1 ≤ p by omega) (show 0 ≤ f.H+1 by omega)
      rcases c.spec with h|⟨hw,_⟩ <;> omega
  subst p
  simp at hx hy
  subst x y
  exact ⟨f.seat_key c.valid.1 s t,rfl,rfl⟩

end DoubleEven.Frame
