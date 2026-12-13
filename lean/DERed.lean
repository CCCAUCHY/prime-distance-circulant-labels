import DEMember
namespace DoubleEven.Frame
variable (f : Frame) {n a : Int}

def Together (n r s : Int) : Prop :=
  ∃ b x y u v, f.Seat b x y ∧ f.Seat b u v ∧ f.rep n x y=r ∧ f.rep n u v=s

theorem from_seats {x y u v d : Int} (s : f.Seat d x y) (t : f.Seat d u v) :
    f.Together n (f.rep n x y) (f.rep n u v) := ⟨d,x,y,u,v,s,t,rfl,rfl⟩

theorem upper_pair (c : Chart n a f) {j : Int} (lo : 0 ≤ j) (hi : j ≤ f.H) :
    f.Together n (f.rep n (-1) j) (f.rep n 0 j) := by
  have hh := c.valid.1.h2
  by_cases j0 : j=0
  · have h0 : ∀ x, -1 ≤ x → x ≤ 0 → f.Seat 0 x j := by
      intro x lx ux
      rcases c.spec with h|⟨h,_⟩
      · exact Or.inl ⟨h,lx,ux,Or.inl ⟨rfl,by omega,by omega⟩⟩
      · have := c.valid.1.sign
        exact Or.inr (Or.inl ⟨h,rfl,by omega,ux,by omega⟩)
    exact f.from_seats (h0 _ (by omega) (by omega)) (h0 _ (by omega) (by omega))
  have moved : f.w=1 → (f.e=1 ∧ j=f.H ∨ f.e= -1 ∧ f.H-1 ≤ j) →
      f.Together n (f.rep n (-1) j) (f.rep n 0 j) := by
    intro hw hs
    let v := j-(f.C+f.e)
    have hx : f.PX 1 1=1 := by unfold PX Frame.a l;omega
    have hy : f.PY 1 1=f.C+f.e := by unfold PY;omega
    have s : ∀ x, -2 ≤ x → x ≤ 0 → f.Seat 0 x v := by
      intro x h1 h2
      exact Or.inr (Or.inl ⟨hw,rfl,h1,h2,by unfold v C;omega⟩)
    refine ⟨0,-2,v,-1,v,s _ (by omega) (by omega),s _ (by omega) (by omega),?_,?_⟩ <;>
      symm <;> apply (f.period c).mpr <;> exact ⟨1,1,by omega,by unfold v;omega⟩
  have ordinary : j < f.H → (5 ≤ f.w ∨ f.e=1 ∨ (2 ≤ j ∧ j ≤ f.H-2)) →
      f.Together n (f.rep n (-1) j) (f.rep n 0 j) := by
    intro jh cond
    apply f.from_seats (d:=2+j) <;>
      exact Or.inr (Or.inr (Or.inl ⟨rfl,by omega,by omega,by omega,jh,cond⟩))
  rcases c.spec with h|⟨hw,⟨he,_,_,_⟩|⟨he,_,_,_⟩⟩
  · by_cases jh : j=f.H
    · apply f.from_seats (d:=1) <;>
        exact Or.inl ⟨h,by omega,by omega,Or.inr ⟨rfl,by omega,by omega⟩⟩
    · exact ordinary (by omega) (by omega)
  · by_cases jh : j=f.H
    · exact moved hw (by omega)
    · exact ordinary (by omega) (by omega)
  · by_cases j1 : j=1
    · apply f.from_seats (d:=0) <;> exact Or.inr (Or.inl ⟨hw,rfl,by omega,by omega,by omega⟩)
    by_cases jh : f.H-1 ≤ j
    · exact moved hw (by omega)
    · exact ordinary (by omega) (by omega)

theorem lower_pair (c : Chart n a f) {i : Int} (lo : 0 ≤ i) (hi : i ≤ f.L) :
    f.Together n (f.rep n i (-1)) (f.rep n i 0) := by
  have hl := c.valid.1.l2
  have he := c.valid.1.sign
  by_cases i0 : i=0
  · rcases c.spec with h|⟨hw,_⟩
    · apply f.from_seats (d:=0) <;>
        exact Or.inl ⟨h,by omega,by omega,Or.inl ⟨rfl,by omega,by omega⟩⟩
    · apply f.from_seats (d:=0) <;> exact Or.inr (Or.inl ⟨hw,rfl,by omega,by omega,by omega⟩)
  by_cases iL : i=f.L
  · rcases c.spec with h|⟨hw,_⟩
    · have hx : f.PX 0 1= -f.l := by unfold PX;omega
      have hy : f.PY 0 1=f.C := by unfold PY;omega
      refine ⟨1,-1,f.H,-1,f.C,?_,?_,?_,?_⟩
      · exact Or.inl ⟨h,by omega,by omega,Or.inr ⟨rfl,by omega,by omega⟩⟩
      · exact Or.inl ⟨h,by omega,by omega,Or.inr ⟨rfl,by unfold C;omega,by unfold C;omega⟩⟩
      · exact (f.period c).mpr ⟨0,1,by unfold l at hx;omega,by unfold C at hy;omega⟩
      · exact (f.period c).mpr ⟨0,1,by unfold l at hx;omega,by omega⟩
    · have hx : f.PX (-1) 0= -f.L-2 := by unfold PX Frame.a;omega
      have hy : f.PY (-1) 0= -f.e := by unfold PY;omega
      refine ⟨0,-2,-1-f.e,-2,-f.e,?_,?_,?_,?_⟩
      · exact Or.inr (Or.inl ⟨hw,rfl,by omega,by omega,by omega⟩)
      · exact Or.inr (Or.inl ⟨hw,rfl,by omega,by omega,by omega⟩)
      · exact (f.period c).mpr ⟨-1,0,by omega,by omega⟩
      · exact (f.period c).mpr ⟨-1,0,by omega,by omega⟩
  · apply f.from_seats (d:=2+f.H+i) <;>
      exact Or.inr (Or.inr (Or.inr ⟨rfl,by omega,by omega,by omega,by omega⟩))

theorem together_same (c : Chart n a f) {x y u v d g : Int}
    (s : f.Member n d x y) (t : f.Member n g u v)
    (eq : f.Together n (f.rep n x y) (f.rep n u v)) : d=g := by
  obtain ⟨b,i,j,k,l,s',t',eq1,eq2⟩ := eq
  exact (f.mem_inj c s (Or.inl s') eq1.symm).1.trans (f.mem_inj c (Or.inl t') t eq2).1

theorem red (c : Chart n a f) {x y i j : Int}
    (unit : ab i+ab j=1)
    (same : f.tone c.valid.1 x y=f.tone c.valid.1 (x+i) (y+j)) :
    f.Together n (f.rep n x y) (f.rep n (x+i) (y+j)) := by
  have symm : ∀ r s, f.Together n r s → f.Together n s r := by
    intro r s hh
    obtain ⟨b,x,y,u,v,h,h',e,e'⟩ := hh
    exact ⟨b,u,v,x,y,h',h,e',e⟩
  have sx : ∀ u v, f.tone c.valid.1 u v=f.tone c.valid.1 (u+1) v →
      f.Together n (f.rep n u v) (f.rep n (u+1) v) := by
    intro u v h
    obtain ⟨p,lo,hi,e1,e2⟩ := f.sameX c h
    rw [e1,e2]
    exact f.upper_pair c lo hi
  have sy : ∀ u v, f.tone c.valid.1 u v=f.tone c.valid.1 u (v+1) →
      f.Together n (f.rep n u v) (f.rep n u (v+1)) := by
    intro u v h
    obtain ⟨p,lo,hi,e1,e2⟩ := f.sameY c h
    rw [e1,e2]
    exact f.lower_pair c lo hi
  unfold ab at unit
  have : (i=1 ∧ j=0) ∨ (i=0 ∧ j=1) ∨ (i= -1 ∧ j=0) ∨ (i=0 ∧ j= -1) := by omega
  rcases this with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp only [Int.add_zero] at *
  · exact sx _ _ same
  · exact sy _ _ same
  · apply symm
    have h := sx (x+ -1) y
    rw [show x+ -1+1=x by omega] at h
    exact h same.symm
  · apply symm
    have h := sy x (y+ -1)
    rw [show y+ -1+1=y by omega] at h
    exact h same.symm

theorem blue (c : Chart n a f) {x y u v i j d g : Int}
    (s : f.Member n d x y) (t : f.Member n g u v) (ne : d≠g)
    (unit : ab i+ab j=1) (eq : f.rep n u v=f.rep n (x+i) (y+j)) :
    f.tone c.valid.1 x y≠f.tone c.valid.1 u v := by
  intro he
  rw [f.tone_eq c eq] at he
  have ht := f.red c unit he
  rw [←eq] at ht
  exact ne (f.together_same c s t ht)

end DoubleEven.Frame
