import DELocal
namespace DoubleEven.Frame
variable (f : Frame) {n a : Int} {J : Int → Int → Int}

theorem axes (_c : Chart n a f) (hj : f.Height J) {y : Int} (p : 0 ≤ y) (q : y ≤ f.H) :
    J 0 y=f.s y-(f.s y-y)%2 ∧ J (-1) y=J 0 y+1 := by
  have h0 := hj.lock 0 y (-0+f.s y) (Or.inl ⟨by omega,by omega,p,q,rfl⟩)
  have := Height.axis f hj p q
  unfold adjust at h0;omega

theorem translate_corner (c : Chart n a f) (hj : f.Height J) (hw : f.w=1) (y : Int) :
    J (-2) y=J (-1) (y+(f.C+f.e))-f.D ∧
    J (-1) y=J 0 (y+(f.C+f.e))-f.D ∧ J (-2) (-f.e)=f.T-f.A := by
  have a1 := hj.move (-2) y 1 1
  have a2 := hj.move (-1) y 1 1
  have hx : 1*f.a-1*f.l=1 := by unfold Frame.a l;omega
  have hy : 1*f.e+1*f.C=f.C+f.e := by omega
  rw [hx,hy,show (-2:Int)+1= -1 by rfl] at a1
  rw [hx,hy,show (-1:Int)+1=0 by rfl] at a2
  have m := hj.move (-2) (-f.e) 1 0
  rw [show -2+(1*f.a-0*f.l)=f.L by unfold Frame.a;omega,
      show -f.e+(1*f.e+0*f.C)=0 by omega] at m
  have := c.valid.1.l2;have := c.evenL
  have a3 := hj.lock f.L 0 (f.t f.L+0) (Or.inr ⟨by omega,by omega,by omega,by omega,rfl⟩)
  rw [c.valid.1.tL] at a3
  have te : f.T%2=0 := by
    rcases c.spec with h|⟨_,⟨_,_,_,e⟩|⟨_,_,_,e⟩⟩
    · omega
    · rw [e];rfl
    · rw [e];rfl
  unfold adjust at a3
  unfold A at *
  omega

theorem minus_values (c : Chart n a f) (hj : f.Height J) (hw : f.w=1)
    (he : f.e= -1) :
    J (-2) (-1)=1 ∧ J (-1) (-1)=0 ∧ J 0 (-1)= -1 ∧
    J (-2) 0=2 ∧ J (-1) 0=1 ∧ J 0 0=0 ∧
    J (-2) 1=3 ∧ J (-1) 1=2 ∧ J 0 1=1 := by
  have hh : 8 ≤ f.H ∧ f=fourth f.L f.H := by
    rcases c.spec with h|⟨_,⟨s,_⟩|⟨_,h,_,e⟩⟩
    · omega
    · omega
    · exact ⟨h,e⟩
  have sa : f.s 1=1 ∧ f.s f.H= -2 ∧ f.s (f.H-1)= -3 ∧ f.D= -3 ∧ f.T=6 ∧ f.A=3 := by
    rw [hh.2]
    dsimp only [fourth,A,B]
    omega
  have ht := c.evenH
  have aa := f.anchors c hj
  have ax := f.axes c hj (y:=f.H) (by omega) (by omega)
  have ay := f.axes c hj (y:=f.H-1) (by omega) (by omega)
  have az := f.axes c hj (y:=1) (by omega) (by omega)
  have a0 := f.translate_corner c hj hw 0
  have a1 := f.translate_corner c hj hw (-1)
  rw [show 0+(f.C+f.e)=f.H by unfold C;omega,show -f.e=1 by omega] at a0
  rw [show -1+(f.C+f.e)=f.H-1 by unfold C;omega] at a1
  omega

theorem plus_values (c : Chart n a f) (hj : f.Height J) (hw : f.w=1)
    (he : f.e=1) :
    J (-2) (-2)=0 ∧ J (-1) (-2)= -1 ∧ (J 0 (-2)=0 ∨ J 0 (-2)= -2) ∧
    J (-2) (-1)=1 ∧ J (-1) (-1)=0 ∧ J 0 (-1)= -1 ∧
    (J (-2) 0=0 ∨ J (-2) 0=2) ∧ J (-1) 0=1 ∧ J 0 0=0 := by
  have hh : 6 ≤ f.H ∧ f=third f.L f.H := by
    rcases c.spec with h|⟨_,⟨_,h,_,e⟩|⟨s,_⟩⟩
    · omega
    · exact ⟨h,e⟩
    · omega
  have sa : f.s f.H=2 ∧ f.D=3 ∧ f.T=4 ∧ f.A=3 := by
    rw [hh.2];dsimp only [third,A,B];omega
  have ht := c.evenH
  have aa := f.anchors c hj
  have ax := f.axes c hj (y:=f.H) (by omega) (by omega)
  have a0 := f.translate_corner c hj hw (-2)
  rw [show -2+(f.C+f.e)=f.H by unfold C;omega,show -f.e= -1 by omega] at a0
  have b0 := hj.edge (-1) (-1) 0 (-1) (by decide)
  have b1 := hj.edge (-1) (-1) (-1) 0 (by decide)
  have b2 := hj.edge (-2) 0 (-1) 0 (by decide)
  have b3 := hj.edge 0 (-2) 0 (-1) (by decide)
  unfold ab at *
  omega

theorem minus_residue (c : Chart n a f) (hj : f.Height J) (hw : f.w=1)
    (he : f.e= -1) {x y : Int} (hx : -2 ≤ x ∧ x ≤ 0) (hy : -1 ≤ y ∧ y ≤ 1) :
    (sqMinus x y-f.tone c.valid.1 x y)%2=1 ∧ (sqMinus x y-J x y)%3=2 := by
  have h := f.minus_values c hj hw he
  rw [f.tone_corner c hw hx.1 hx.2 (by omega) hy.2,he]
  have xx : x= -2 ∨ x= -1 ∨ x=0 := by omega
  have yy : y= -1 ∨ y=0 ∨ y=1 := by omega
  rcases xx with rfl|rfl|rfl <;> rcases yy with rfl|rfl|rfl <;> unfold sqMinus <;> omega

theorem plus_residue (c : Chart n a f) (hj : f.Height J) (hw : f.w=1)
    (he : f.e=1) {x y : Int} (hx : -2 ≤ x ∧ x ≤ 0) (hy : -2 ≤ y ∧ y ≤ 0) :
    let z := sqPlus (highI J) (highJ J) x y
    (z-f.tone c.valid.1 x y)%2=1 ∧ (z-J x y)%3=0 := by
  have h := f.plus_values c hj hw he
  rw [f.tone_corner c hw hx.1 hx.2 hy.1 (by omega),he]
  have xx : x= -2 ∨ x= -1 ∨ x=0 := by omega
  have yy : y= -2 ∨ y= -1 ∨ y=0 := by omega
  rcases xx with rfl|rfl|rfl <;> rcases yy with rfl|rfl|rfl <;>
    dsimp only [sqPlus,highI,highJ] <;> omega

theorem local_match (c : Chart n a f) (hj : f.Height J) {d x y u v : Int}
    (s : f.Member n d x y) (t : f.Member n d u v) :
    (f.off J d x y-f.tone c.valid.1 x y)%2=(f.off J d u v-f.tone c.valid.1 u v)%2 ∧
    (f.off J d x y-J x y)%3=(f.off J d u v-J u v)%3 := by
  have hh := c.valid.1.h2;have hl := c.valid.1.l2
  rcases f.mem_pair c s t with ⟨p,q⟩|⟨hd,rfl,rfl⟩
  · unfold Seat at p q
    rcases p with h|h|h|h
    · have hw := h.1
      rcases h.2.2.2 with ⟨rfl,a1,a2⟩|⟨rfl,a1,a2⟩
      · simp only [off,ite_eq_left hw]
        have h1 := f.low_residue c hj (x:=x) (y:=y) (by omega)
        have h2 := f.low_residue c hj (x:=u) (y:=v) (by omega)
        exact ⟨h1.1.trans h2.1.symm,h1.2.trans h2.2.symm⟩
      · simp only [off,ite_eq_right (by decide : (1:Int)≠0)]
        have h1 := f.high_residue c hj (x:=x) (y:=y) (by unfold C;omega)
        have h2 := f.high_residue c hj (x:=u) (y:=v) (by unfold C;omega)
        exact ⟨h1.1.trans h2.1.symm,h1.2.trans h2.2.symm⟩
    · obtain ⟨hw,rfl,_,_,rest⟩ := h
      have h5 : ¬5 ≤ f.w := by omega
      simp only [off,ite_eq_right h5]
      rcases rest with ⟨he,_,_⟩|⟨he,_,_⟩
      · rw [ite_eq_left he,ite_eq_left he]
        have h1 := f.plus_residue c hj hw he (x:=x) (y:=y) (by omega) (by omega)
        have h2 := f.plus_residue c hj hw he (x:=u) (y:=v) (by omega) (by omega)
        exact ⟨h1.1.trans h2.1.symm,h1.2.trans h2.2.symm⟩
      · have ne : f.e ≠ 1 := by omega
        rw [ite_eq_right ne,ite_eq_right ne]
        have h1 := f.minus_residue c hj hw he (x:=x) (y:=y) (by omega) (by omega)
        have h2 := f.minus_residue c hj hw he (x:=u) (y:=v) (by omega) (by omega)
        exact ⟨h1.1.trans h2.1.symm,h1.2.trans h2.2.symm⟩
    · have ht : u ≥ -1 ∧ u ≤ 0 ∧ y=v := by omega
      rw [←ht.2.2]
      have d0 : d≠0 := by omega
      have d1 : d≠1 := by omega
      have d2 : d<2+f.H := by omega
      simp only [off,ite_eq_right d0,ite_eq_right d1,ite_eq_left d2]
      have h1 := Height.axis f hj (j:=y) (by omega) (by omega)
      have h2 := f.tone_U c.valid.1 (j:=y) (by omega) (by omega)
      have xx : x= -1 ∨ x=0 := by omega
      have uu : u= -1 ∨ u=0 := by omega
      rcases xx with rfl|rfl <;> rcases uu with rfl|rfl <;> omega
    · have ht : v ≥ -1 ∧ v ≤ 0 ∧ x=u := by omega
      rw [←ht.2.2]
      have d0 : d≠0 := by omega
      have d1 : d≠1 := by omega
      have d2 : ¬d<2+f.H := by omega
      have d3 : d<f.start := by unfold start;omega
      simp only [off,ite_eq_right d0,ite_eq_right d1,ite_eq_right d2,ite_eq_left d3]
      have h1 := Height.row f hj (i:=x) (by omega) (by omega)
      have h2 := f.tone_V c.valid.1 (i:=x) (by omega) (by omega)
      have yy : y= -1 ∨ y=0 := by omega
      have vv : v= -1 ∨ v=0 := by omega
      rcases yy with rfl|rfl <;> rcases vv with rfl|rfl <;> omega
  · exact ⟨rfl,rfl⟩

end DoubleEven.Frame
