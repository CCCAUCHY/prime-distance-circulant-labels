import DETiles
namespace DoubleEven.Frame
variable (f : Frame) {n a : Int} {J : Int → Int → Int}

theorem tone_axis (h : f.Common) {y : Int} (lo : 0 ≤ y) (up : y ≤ f.H) :
    f.tone h 0 y=y%2 := by
  have eq : f.gate y 0=0 := by simp [gate,f.wall_zero lo up]
  have hg := f.gate_step h y 0
  have lev : f.Level 0 y 0 := by unfold Level;omega
  rw [f.tone_at h lev];omega

theorem tone_row (h : f.Common) {x : Int} (lo : 0 ≤ x) (up : x ≤ f.l) :
    f.tone h x 0=x%2 := by
  have := h.h2; have := h.l2;have := h.w1
  have z := f.wall_zero (j:=0) (by omega) (by omega)
  have eq : f.gate 0 0=0 := by simp [gate,z]
  have l := (f.wall_step h (-1)).imp_right And.left
  rw [show (-1:Int)+1=0 by rfl,z] at l
  have ht : x < f.gate 0 1 := by
    unfold gate
    rcases h.sign with e|e
    · rw [e,show (0:Int)-1 * -1=1 by decide,f.wall_zero (by omega) (by omega)]
      unfold Frame.a;unfold Frame.l at *;omega
    · rw [e,show (0:Int)-1 * 1= -1 by decide]
      unfold Frame.a;unfold Frame.l at *;omega
  have lev : f.Level x 0 0 := by unfold Level;rw [Int.zero_add];omega
  rw [f.tone_at h lev];omega

theorem tone_extra (h : f.Common) : f.tone h (-1) (-1) = 1 := by
  have := h.h2;have := h.l2;have := h.w1
  have z := f.wall_zero (j:=0) (by omega) (by omega)
  have l := (f.wall_step h (-1)).imp_right And.left
  rw [show (-1:Int)+1=0 by rfl,z] at l
  have u : f.wall (-2)=f.l := by
    have ht := f.wall_move h (-2) 1
    rw [Int.one_mul,show -2+f.C=f.H-1 by unfold C;omega,
        f.wall_zero (by omega) (by omega),Int.one_mul] at ht
    omega
  have lev : f.Level (-1) (-1) (-1) := by
    unfold Level gate
    rw [show (-1:Int)+1=0 by rfl,Int.zero_mul,Int.zero_mul,Int.sub_zero]
    rcases h.sign with e|e
    · rw [e,show (-1:Int)- -1 * -1= -2 by decide,u]
      unfold Frame.a;unfold Frame.l at *;omega
    · rw [e,show (-1:Int)- -1 * 1=0 by decide,z]
      unfold Frame.a;unfold Frame.l at *;omega
  rw [f.tone_at h lev];decide

theorem wall_small (h : f.Common) {y : Int} (lo : -f.C ≤ y) (up : y ≤ f.H) :
    f.wall y=(if y<0 then f.l else 0) := by
  by_cases hy : y<0
  · have he := f.wall_move h y 1
    rw [Int.one_mul,Int.one_mul,f.wall_zero (by omega) (by unfold C;omega)] at he
    rw [ite_eq_left hy];omega
  · rw [ite_eq_right hy,f.wall_zero (by omega) up]

theorem tone_corner (c : Chart n a f) (hw : f.w=1) {x y : Int}
    (h1 : -2 ≤ x) (h2 : x ≤ 0) (h3 : -2 ≤ y) (h4 : y ≤ 1) :
    f.tone c.valid.1 x y =
      (x+y-(if x= -2 ∧ y+f.e<0 then  -2 else if x<0 ∨ y<0 then -1 else 0))%2 := by
  have hh : 6 ≤ f.H ∧ 6 ≤ f.L := by
    rcases c.spec with z|⟨_,⟨_,_,_,_⟩|⟨_,_,_,_⟩⟩ <;> omega
  have he := c.valid.1.sign
  have ga (k : Int) (lo : -2 ≤ k) (up : k ≤ 1) :
      f.gate y k = k*f.a + (if y-k*f.e < 0 then f.l else 0) := by
    unfold gate
    rw [f.wall_small c.valid.1]
    · unfold C;rcases he with e|e <;> rw [e] <;> omega
    · rcases he with e|e <;> rw [e] <;> omega
  apply f.tone_at
  unfold Level
  split
  · rw [ga (-2) (by omega) (by omega),ga (-2+1) (by omega) (by omega)]
    unfold Frame.a l
    omega
  · split
    · rw [ga (-1) (by omega) (by omega),ga (-1+1) (by omega) (by omega)]
      unfold Frame.a l
      omega
    · rw [ga 0 (by omega) (by omega),ga (0+1) (by omega) (by omega)]
      unfold Frame.a l
      omega

theorem anchors (c : Chart n a f) (hj : f.Height J) :
    J 0 0=0 ∧ J (-1) 0=1 ∧ J 0 (-1)= -1 := by
  have hh := c.valid.1.h2
  have hl := c.valid.1.l2
  have a0 : f.U 0 0 0 := by unfold U;rw [c.valid.1.s0];omega
  have h0 := hj.lock _ _ _ (Or.inl a0)
  have h1 := Height.axis f hj (j:=0) (by omega) (by omega)
  have h2 := Height.row f hj (i:=0) (by omega) (by omega)
  unfold adjust at h0;omega

theorem low_residue (c : Chart n a f) (hj : f.Height J) {x y : Int}
    (s : -1 ≤ x ∧ x ≤ 0 ∧ -1 ≤ y ∧ y ≤ 0) :
    let z := sqLo (shapeLow J) x y
    (z-f.tone c.valid.1 x y)%2=1 ∧ (z-J x y)%3=2 := by
  have := c.valid.1.h2;have := c.valid.1.l2
  have hh := f.anchors c hj
  have ax := f.tone_axis c.valid.1 (y:=0) (by omega) (by omega)
  have tx := f.tone_U c.valid.1 (j:=0) (by omega) (by omega)
  have ty := f.tone_V c.valid.1 (i:=0) (by omega) (by omega)
  have ext := f.tone_extra c.valid.1
  have p := pick_ok (J (-1) (-1)-J (-1) 0)
  have xx : x= -1 ∨ x=0 := by omega
  have yy : y= -1 ∨ y=0 := by omega
  rcases xx with rfl|rfl <;> rcases yy with rfl|rfl <;> dsimp only [sqLo,shapeLow] <;> omega

theorem high_residue (c : Chart n a f) (hj : f.Height J) {x y : Int}
    (s : -1 ≤ x ∧ x ≤ 0 ∧ f.H ≤ y ∧ y ≤ f.C) :
    let z := sqHi (f.shapeHigh J) x (y-f.H)
    (z-f.tone c.valid.1 x y)%2=1 ∧ (z-J x y)%3=(2-J 0 f.H)%3 := by
  have := c.valid.1.h2;have := c.valid.1.l2
  have := c.evenL;have := c.evenH
  have ax := f.tone_axis c.valid.1 (y:=f.H) (by omega) (by omega)
  have tx := f.tone_U c.valid.1 (j:=f.H) (by omega) (by omega)
  have ty := f.tone_row c.valid.1 (x:=f.L) (by omega) (by unfold l;omega)
  have tz := f.tone_row c.valid.1 (x:=f.l) (by unfold l;omega) (by omega)
  have e0 : f.rep n (-1) f.C=f.rep n f.L 0 :=
    (f.period c).mpr ⟨0,1,by unfold PX l;omega,by unfold PY;omega⟩
  have e1 : f.rep n 0 f.C=f.rep n f.l 0 :=
    (f.period c).mpr ⟨0,1,by unfold PX;omega,by unfold PY;omega⟩
  have tx0 := f.tone_eq c e0
  have tx1 := f.tone_eq c e1
  have hm := hj.move f.L (-1) 0 1
  have hu := hj.move f.L 0 0 1
  rw [show f.L+(0*f.a-1*f.l)= -1 by unfold l;omega,show -1+(0*f.e+1*f.C)=f.H by unfold C;omega] at hm
  rw [show f.L+(0*f.a-1*f.l)= -1 by unfold l;omega,show 0+(0*f.e+1*f.C)=f.C by omega] at hu
  have a1 := Height.axis f hj (j:=f.H) (by omega) (by omega)
  have a2 := Height.row f hj (i:=f.L) (by omega) (by omega)
  have p := pick_ok (J 0 f.H-J 0 f.C)
  have xx : x= -1 ∨ x=0 := by omega
  have yy : y=f.H ∨ y=f.C := by unfold C at *;omega
  have hc : f.C=f.H+1 := rfl
  have : f.l=f.L+1 := rfl
  rcases xx with rfl|rfl <;> rcases yy with rfl|rfl <;> dsimp only [sqHi,shapeHigh] <;> omega

end DoubleEven.Frame
