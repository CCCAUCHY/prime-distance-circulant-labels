import DEContactsGraph

namespace DoubleEven.Frame
variable (f : Frame) {n a b : Int}

abbrev limit (n : Int) := f.start+n

def Member (n d x y : Int) : Prop := f.Seat d x y ∨
  (y=0 ∧ 0 ≤ x ∧ x<n ∧ d=f.start+x ∧ ∀ g i j, f.Seat g i j → f.rep n i j ≠ x)

variable {d g x y u v i j : Int}

theorem mem_bound (h : Hyp n a b) (c : Chart n a f) (s : f.Member n d x y) :
    0 ≤ d ∧ d < f.limit n := by
  have := h.npos;have := c.valid.1.h2;have := c.valid.1.l2
  unfold limit
  rcases s with s|s
  · have := f.seat_idx c.valid.1 s;omega
  · unfold start at *;omega

theorem mem_exists (n : Int) {r : Int} (lo : 0 ≤ r) (up : r<n) :
    ∃ d x y, f.Member n d x y ∧ f.rep n x y=r := by
  by_cases h : ∃ d x y, f.Seat d x y ∧ f.rep n x y=r
  · obtain ⟨d,x,y,hd,he⟩ := h
    exact ⟨d,x,y,Or.inl hd,he⟩
  · refine ⟨f.start+r,r,0,Or.inr ⟨rfl,lo,up,rfl,?_⟩,?_⟩
    · exact fun g i j s e => h ⟨g,i,j,s,e⟩
    · simp [rep,Int.emod_eq_of_lt lo up]

theorem mem_inj (c : Chart n a f) (s : f.Member n d x y) (t : f.Member n g u v)
    (eq : f.rep n x y=f.rep n u v) : d=g ∧ x=u ∧ y=v := by
  rcases s with s|⟨rfl,hx,hx',rfl,ax⟩ <;>
    rcases t with t|⟨rfl,hu,hu',rfl,au⟩
  · exact f.seat_inj c s t eq
  · have : f.rep n u 0=u := by simp [rep,Int.emod_eq_of_lt hu hu']
    exact False.elim (au _ _ _ s (eq.trans this))
  · have : f.rep n x 0=x := by simp [rep,Int.emod_eq_of_lt hx hx']
    exact False.elim (ax _ _ _ t (eq.symm.trans this))
  · simp [rep,Int.emod_eq_of_lt hx hx',Int.emod_eq_of_lt hu hu'] at eq
    subst u;exact ⟨rfl,rfl,rfl⟩

theorem mem_pair (c : Chart n a f) (s : f.Member n d x y) (t : f.Member n d u v) :
    (f.Seat d x y ∧ f.Seat d u v) ∨ (f.start ≤ d ∧ x=u ∧ y=v) := by
  rcases s with s|s <;> rcases t with t|t
  · exact Or.inl ⟨s,t⟩
  · have := f.seat_idx c.valid.1 s;omega
  · have := f.seat_idx c.valid.1 t;omega
  · omega

theorem mem_box (c : Chart n a f) (s : f.Member n d x y) (t : f.Member n d u v)
    (p : Between x i u) (q : Between y j v) : f.Member n d i j := by
  rcases f.mem_pair c s t with hh|hh
  · exact Or.inl (f.box c.valid.1 hh.1 hh.2 p q)
  · unfold Between at p q
    rw [show i=x by omega,show j=y by omega];exact s

theorem mem_diam (c : Chart n a f) (s : f.Member n d x y) (t : f.Member n d u v) :
    (d ≥ 2 ∧ ab (u-x)+ab (v-y) ≤ 1) ∨
    (d < 2 ∧ (ab (u-x)+ab (v-y) ≤ 2 ∨ f.w=1 ∧ ab (u-x)+ab (v-y) ≤ 4)) := by
  rcases f.mem_pair c s t with hh|hh
  · exact f.diam c.valid.1 hh.1 hh.2
  · have := c.valid.1.l2;have := c.valid.1.h2
    unfold start at hh
    left;unfold ab;omega

theorem small (h : Hyp n a b) (c : Chart n a f)
    (s : f.Member n d x y) (t : f.Member n g u v) (ne : d≠g)
    (a1 : ab i+ab j=1) (eq : f.rep n u v=f.rep n (x+i) (y+j)) : 2 ≤ d ∨ 2 ≤ g := by
  have := c.valid.1.l2;have := c.valid.1.h2
  rcases s with s|s
  · rcases t with t|t
    · exact f.small_side h c s t ne a1 eq
    · unfold start at t;omega
  · unfold start at s;omega

theorem back {x y u v i j : Int} (eq : f.rep n u v=f.rep n (x+i) (y+j)) :
    f.rep n (u-i) (v-j)=f.rep n x y := by
  have := f.rep_add eq (-i) (-j)
  rw [show x+i+ -i=x by omega,show y+j+ -j=y by omega,
      show u+ -i=u-i by omega,show v+ -j=v-j by omega] at this
  exact this

theorem same_block (h : Hyp n a b) (c : Chart n a f)
    (s : f.Member n d x y) (t : f.Member n d u v)
    (a1 : ab i+ab j=1) (eq : f.rep n u v=f.rep n (x+i) (y+j)) : u=x+i ∧ v=y+j := by
  have := f.mem_diam c s t
  apply f.sep h c eq
  left
  have := ab_triangle x u (x+i)
  have := ab_triangle y v (y+j)
  unfold ab at *
  omega

set_option maxHeartbeats 650000

theorem contacts (h : Hyp n a b) (c : Chart n a f)
    {x' y' u' v' k l : Int}
    (s : f.Member n d x y) (s' : f.Member n d x' y')
    (t : f.Member n g u v) (t' : f.Member n g u' v') (ne : d≠g)
    (a1 : ab i+ab j=1) (a2 : ab k+ab l=1)
    (eq : f.rep n u v=f.rep n (x+i) (y+j))
    (eq' : f.rep n u' v'=f.rep n (x'+k) (y'+l)) :
    x'-x=u'-u ∧ y'-y=v'-v ∧ ab (x'-x)+ab (y'-y) ≤ 1 := by
  have ss := f.mem_diam c s s'
  have tt := f.mem_diam c t t'
  have little := f.small h c s t ne a1 eq
  have move := f.rep_add eq (u'-u) (v'-v)
  rw [show u+(u'-u)=u' by omega,show v+(v'-v)=v' by omega,eq'] at move
  have gap : ab (x'+k-(x+i+(u'-u)))+ab (y'+l-(y+j+(v'-v))) ≤
      ab (x'-x)+ab (y'-y)+(ab (u'-u)+ab (v'-v))+2 := by
    have ax := ab_ge (x'-x)
    have ay := ab_ge (y'-y)
    have au := ab_ge (u'-u)
    have av := ab_ge (v'-v)
    have ai := ab_ge i;have aj := ab_ge j;have ak := ab_ge k;have al := ab_ge l
    generalize ab (x'-x)=a' at *
    generalize ab (y'-y)=b' at *
    generalize ab (u'-u)=c' at *
    generalize ab (v'-v)=d' at *
    generalize ab i=ii at *
    generalize ab j=jj at *
    generalize ab k=kk at *
    generalize ab l=ll at *
    unfold ab
    omega
  have align := f.sep h c move (by omega)
  have dirs : i=k ∧ j=l := by
    apply rectangle_contact (x:=x'-x) (y:=y'-y) a1 a2
    · intro p
      have box := f.mem_box (i:=x+i) (j:=y+j) c s s'
        (by unfold Between at *;omega) (by unfold Between at *;omega)
      exact ne (f.mem_inj c box t eq.symm).1
    · intro p
      have box := f.mem_box (i:=x'+k) (j:=y'+l) c s s'
        (by unfold Between at *;omega) (by unfold Between at *;omega)
      exact ne (f.mem_inj c box t' eq'.symm).1
    · intro p
      have box := f.mem_box (i:=u-i) (j:=v-j) c t t'
        (by unfold Between at *;omega) (by unfold Between at *;omega)
      exact ne (f.mem_inj c s box (f.back eq).symm).1
    · intro p
      have box := f.mem_box (i:=u'-k) (j:=v'-l) c t t'
        (by unfold Between at *;omega) (by unfold Between at *;omega)
      exact ne (f.mem_inj c s' box (f.back eq').symm).1
  have ex : x'-x=u'-u := by omega
  have ey : y'-y=v'-v := by omega
  rw [←ex,←ey] at tt
  exact ⟨ex,ey,by omega⟩

end DoubleEven.Frame
