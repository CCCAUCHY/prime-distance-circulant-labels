import DEBig
namespace DoubleEven.Frame
variable (f : Frame) {n a b : Int} {J : Int → Int → Int}

def Link (n : Int) (J : Int → Int → Int) (d g z : Int) : Prop :=
  d ≠ g ∧ ∃ x y u v i j, f.Member n d x y ∧ f.Member n g u v ∧
    ab i+ab j=1 ∧ f.rep n u v=f.rep n (x+i) (y+j) ∧ z=f.off J g u v-f.off J d x y

variable {d g z z' : Int}

theorem reverse (l : f.Link n J d g z) : f.Link n J g d (-z) := by
  obtain ⟨ne,x,y,u,v,i,j,s,t,un,eq,hd⟩ := l
  have h := f.back eq
  rw [show u-i=u+ -i by omega,show v-j=v+ -j by omega] at h
  exact ⟨Ne.symm ne,u,v,x,y,-i,-j,t,s,by rw [ab_sym,ab_sym];exact un,h.symm,by omega⟩

theorem link_bounds (h : Hyp n a b) (c : Chart n a f) (l : f.Link n J d g z) :
    0 ≤ d ∧ d < f.limit n ∧ 0 ≤ g ∧ g < f.limit n ∧ -14 ≤ z ∧ z ≤ 14 := by
  obtain ⟨ne,x,y,u,v,i,j,s,t,un,eq,hd⟩ := l
  have a1 := f.mem_bound h c s
  have a2 := f.mem_bound h c t
  have z1 := (f.tile_check c J s s).1
  have z2 := (f.tile_check c J t t).1
  unfold Range at z1 z2
  rcases c.spec with h|⟨h,_⟩ <;> omega

theorem even_step (_c : Chart n a f) {x y u v : Int}
    (_s : f.Member n d x y) (_t : f.Member n d u v) (ge : 2 ≤ d) :
    (f.off J d u v-f.off J d x y)%2=0 := by
  have d0 : d≠0 := by omega
  have d1 : d≠1 := by omega
  simp only [off,ite_eq_right d0,ite_eq_right d1]
  split <;> (try split) <;> omega

theorem link_unique (h : Hyp n a b) (c : Chart n a f) (hj : f.Height J)
    (l : f.Link n J d g z) (l' : f.Link n J d g z') : z=z' := by
  obtain ⟨ne,x,y,u,v,i,j,s,t,un,eq,hd⟩ := l
  obtain ⟨_,x',y',u',v',k,m,s',t',un',eq',hd'⟩ := l'
  obtain ⟨ex,ey,dist⟩ := f.contacts h c s s' t t' ne un un' eq eq'
  by_cases zero : x'=x ∧ y'=y
  · have eu : u'=u := by omega
    have ev : v'=v := by omega
    rw [zero.1,zero.2,eu,ev] at hd'
    exact hd.trans hd'.symm
  have dis : ab (x'-x)+ab (y'-y)=1 := by unfold ab at *;omega
  have dis' : ab (u'-u)+ab (v'-v)=1 := by rw [←ex,←ey];exact dis
  have a1 := ((f.tile_check c J s s').2.2 dis).2
  have a2 := ((f.tile_check c J t t').2.2 dis').2
  have col1 := (f.local_match c hj s s').1
  have col2 := (f.local_match c hj t t').1
  have ne1 := f.blue c s t ne un eq
  have ne2 := f.blue c s' t' ne un' eq'
  have even : (f.off J d x' y'-f.off J d x y)%2=0 ∨
      (f.off J g u' v'-f.off J g u v)%2=0 := by
    rcases f.small h c s t ne un eq with w|w
    · exact Or.inl (f.even_step c s s' w)
    · exact Or.inr (f.even_step c t t' w)
  unfold tone at ne1 ne2 col1 col2
  have ev1 : (f.off J d x' y'-f.off J d x y)%2=0 := by omega
  have ev2 : (f.off J g u' v'-f.off J g u v)%2=0 := by omega
  have h1 := a1 ev1
  have h2 := a2 ev2
  omega

/-- A simultaneous modular assignment for every oriented link. -/
def Solution (n : Int) (J : Int → Int → Int) (p : Int) : Prop :=
    ∃ X : Int → Int, ∀ d g z, f.Link n J d g z → (X g-X d+z)%p≠0

theorem representative (n : Int) (b : Int → Int → Int → Int)
    (compat : ∀ d x y u v, f.Member n d x y → f.Member n d u v → b d x y=b d u v) :
    ∃ X : Int → Int, ∀ d x y, f.Member n d x y → X d=b d x y := by
  have choose : ∀ d, ∃ k : Int, ∀ x y, f.Member n d x y → k=b d x y := by
    intro d
    by_cases h : ∃ x y, f.Member n d x y
    · obtain ⟨x,y,s⟩ := h
      exact ⟨b d x y,fun u v t => compat d x y u v s t⟩
    · exact ⟨0,fun x y s => False.elim (h ⟨x,y,s⟩)⟩
  exact ⟨fun d => (choose d).choose,fun d => (choose d).choose_spec⟩

theorem mod_two (c : Chart n a f) (hj : f.Height J) : f.Solution n J 2 := by
  obtain ⟨X,hx⟩ := f.representative n
    (fun d x y => -((f.off J d x y-f.tone c.valid.1 x y)%2))
    (fun _ _ _ _ _ s t => congrArg Neg.neg (f.local_match c hj s t).1)
  refine ⟨X,?_⟩
  intro d g z l
  obtain ⟨ne,x,y,u,v,i,j,s,t,un,eq,hd⟩ := l
  rw [hx d x y s,hx g u v t]
  have := f.blue c s t ne un eq
  unfold tone at *
  omega

theorem mod_three (c : Chart n a f) (hj : f.Height J) : f.Solution n J 3 := by
  obtain ⟨X,hx⟩ := f.representative n
    (fun d x y => -((f.off J d x y-J x y)%3))
    (fun _ _ _ _ _ s t => congrArg Neg.neg (f.local_match c hj s t).2)
  refine ⟨X,?_⟩
  intro d g z l
  obtain ⟨ne,x,y,u,v,i,j,s,t,un,eq,hd⟩ := l
  rw [hx d x y s,hx g u v t]
  have hu := Height.constant f c hj eq
  have he := hj.edge x y (x+i) (y+j) (by rw [show x+i-x=i by omega,show y+j-y=j by omega];exact un)
  unfold ab at he
  omega

end DoubleEven.Frame
