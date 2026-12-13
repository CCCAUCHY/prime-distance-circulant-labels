import W3Arithmetic

/- These proofs use the original geometric definitions without changes.
   Each selected proof is specialized to W3Data. audit_reuse.py compares
   the text to the locked source in the same directory. -/
namespace DoubleEven.Frame
open ColumnTransfer OddHeight EvenPair

variable (f : Frame) {n a : ℤ} {J : ℤ → ℤ → ℤ} {X : ℤ → ℤ}
variable {d g x y u v i j z z' : ℤ}

set_option maxHeartbeats 1200000

-- DEContactsGraph

theorem w3_apart (h : W3Data n a) (c : Chart n a f) {x y u v i j : Int}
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
    exact f.w3_unequal_l h c (by omega)

theorem w3_small_side (h : W3Data n a) (c : Chart n a f) {x y u v i j d g : Int}
    (s : f.Seat d x y) (t : f.Seat g u v) (ne : d≠g) (a1 : ab i+ab j=1)
    (eq : f.rep n u v=f.rep n (x+i) (y+j)) : 2 ≤ d ∨ 2 ≤ g := by
  have := f.seat_idx c.valid.1 s
  have := f.seat_idx c.valid.1 t
  by_cases hh : 2 ≤ d ∨ 2 ≤ g
  · exact hh
  have : d=0 ∧ g=1 ∨ g=0 ∧ d=1 := by omega
  rcases this with he|he
  · rcases he with ⟨rfl,rfl⟩
    exact False.elim (f.w3_apart h c s t a1 eq)
  · rcases he with ⟨rfl,rfl⟩
    have rev := f.rep_add eq (-i) (-j)
    rw [show x+i+ -i=x by omega,show y+j+ -j=y by omega] at rev
    exact False.elim (f.w3_apart h c t s (by rw [ab_sym,ab_sym];exact a1) rev.symm)

-- DEMember

theorem w3_mem_bound (h : W3Data n a) (c : Chart n a f) (s : f.Member n d x y) :
    0 ≤ d ∧ d < f.limit n := by
  have := h.npos;have := c.valid.1.h2;have := c.valid.1.l2
  unfold limit
  rcases s with s|s
  · have := f.seat_idx c.valid.1 s;omega
  · unfold start at *;omega

theorem w3_small (h : W3Data n a) (c : Chart n a f)
    (s : f.Member n d x y) (t : f.Member n g u v) (ne : d≠g)
    (a1 : ab i+ab j=1) (eq : f.rep n u v=f.rep n (x+i) (y+j)) : 2 ≤ d ∨ 2 ≤ g := by
  have := c.valid.1.l2;have := c.valid.1.h2
  rcases s with s|s
  · rcases t with t|t
    · exact f.w3_small_side h c s t ne a1 eq
    · unfold start at t;omega
  · unfold start at s;omega

theorem w3_same_block (h : W3Data n a) (c : Chart n a f)
    (s : f.Member n d x y) (t : f.Member n d u v)
    (a1 : ab i+ab j=1) (eq : f.rep n u v=f.rep n (x+i) (y+j)) : u=x+i ∧ v=y+j := by
  have := f.mem_diam c s t
  apply f.w3_sep h c eq
  left
  have := ab_triangle x u (x+i)
  have := ab_triangle y v (y+j)
  unfold ab at *
  omega

theorem w3_contacts (h : W3Data n a) (c : Chart n a f)
    {x' y' u' v' k l : Int}
    (s : f.Member n d x y) (s' : f.Member n d x' y')
    (t : f.Member n g u v) (t' : f.Member n g u' v') (ne : d≠g)
    (a1 : ab i+ab j=1) (a2 : ab k+ab l=1)
    (eq : f.rep n u v=f.rep n (x+i) (y+j))
    (eq' : f.rep n u' v'=f.rep n (x'+k) (y'+l)) :
    x'-x=u'-u ∧ y'-y=v'-v ∧ ab (x'-x)+ab (y'-y) ≤ 1 := by
  have ss := f.mem_diam c s s'
  have tt := f.mem_diam c t t'
  have little := f.w3_small h c s t ne a1 eq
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
  have align := f.w3_sep h c move (by omega)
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

-- DELink

theorem w3_link_bounds (h : W3Data n a) (c : Chart n a f) (l : f.Link n J d g z) :
    0 ≤ d ∧ d < f.limit n ∧ 0 ≤ g ∧ g < f.limit n ∧ -14 ≤ z ∧ z ≤ 14 := by
  obtain ⟨ne,x,y,u,v,i,j,s,t,un,eq,hd⟩ := l
  have a1 := f.w3_mem_bound h c s
  have a2 := f.w3_mem_bound h c t
  have z1 := (f.tile_check c J s s).1
  have z2 := (f.tile_check c J t t).1
  unfold Range at z1 z2
  rcases c.spec with h|⟨h,_⟩ <;> omega

theorem w3_link_unique (h : W3Data n a) (c : Chart n a f) (hj : f.Height J)
    (l : f.Link n J d g z) (l' : f.Link n J d g z') : z=z' := by
  obtain ⟨ne,x,y,u,v,i,j,s,t,un,eq,hd⟩ := l
  obtain ⟨_,x',y',u',v',k,m,s',t',un',eq',hd'⟩ := l'
  obtain ⟨ex,ey,dist⟩ := f.w3_contacts h c s s' t t' ne un un' eq eq'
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
    rcases f.w3_small h c s t ne un eq with w|w
    · exact Or.inl (f.even_step c s s' w)
    · exact Or.inr (f.even_step c t t' w)
  unfold tone at ne1 ne2 col1 col2
  have ev1 : (f.off J d x' y'-f.off J d x y)%2=0 := by omega
  have ev2 : (f.off J g u' v'-f.off J g u v)%2=0 := by omega
  have h1 := a1 ev1
  have h2 := a2 ev2
  omega

-- DECount

theorem w3_rank_exists (h : W3Data n a) (c : Chart n a f) : ∃ R, f.Ranking n R := by
  have hn:=h.npos
  have aux : ∀ u v, ∃ d, ∀ k x y, f.Member n k x y → f.rep n x y=f.rep n u v → d=k := by
    intro u v
    obtain ⟨d,x,y,m,e⟩ := f.mem_exists n
      (show 0 ≤ f.rep n u v from Int.emod_nonneg _ (by omega))
      (Int.emod_lt_of_pos _ (by omega))
    exact ⟨d,fun k i j m' e' => (f.mem_inj c m m' (e.trans e'.symm)).1⟩
  exact ⟨fun u v => (aux u v).choose,fun d x y u v => (aux u v).choose_spec d x y⟩

theorem w3_four (h : W3Data n a) (c : Chart n a f) (J : Int → Int → Int) (d : Int) :
    ∃ r s t w, ∀ g z, g < d → f.Link n J d g z → g=r ∨ g=s ∨ g=t ∨ g=w := by
  obtain ⟨R,hr⟩ := f.w3_rank_exists h c
  have hh := c.valid.1.h2;have hl := c.valid.1.l2
  by_cases tiny : d<2
  · refine ⟨0,0,0,0,?_⟩
    intro g z gd l
    have := f.w3_link_bounds h c l
    omega
  by_cases single : f.start ≤ d
  · let x := d-f.start
    refine ⟨R (x-1) 0,R (x+1) 0,R x (-1),R x 1,?_⟩
    intro g z _ l
    obtain ⟨ne,u,v,i,j,k,m,s,t,un,eq,_⟩ := l
    have ux : u=x ∧ v=0 := by
      rcases s with s|s
      · have := f.seat_idx c.valid.1 s;omega
      · unfold x;omega
    have rg := hr _ _ _ _ _ t eq
    unfold ab at un
    rw [ux.1,ux.2,Int.zero_add] at rg
    have : (k= -1 ∧ m=0) ∨ (k=1 ∧ m=0) ∨ (k=0 ∧ m= -1) ∨ (k=0 ∧ m=1) := by omega
    rcases this with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact Or.inl rg.symm
    · exact Or.inr (Or.inl rg.symm)
    · rw [Int.add_zero] at rg;exact Or.inr (Or.inr (Or.inl rg.symm))
    · rw [Int.add_zero] at rg;exact Or.inr (Or.inr (Or.inr rg.symm))
  by_cases short : d<2+f.H
  · let y := d-2
    refine ⟨R (-2) y,R 1 y,R 0 (y-1),R 0 (y+1),?_⟩
    intro g z _ l
    obtain ⟨ne,u,v,i,j,k,m,s,t,un,eq,_⟩ := l
    have seat : f.Seat d u v := by rcases s with s|s;exact s;omega
    have yv : v=y ∧ 1 ≤ y ∧ y<f.H ∧ (u= -1 ∨ u=0) := by
      unfold Seat at seat;unfold y;omega
    have rg := hr _ _ _ _ _ t eq
    rw [yv.1] at rg
    have pair : ∀ q, 0 ≤ q → q ≤ f.H → R (-1) q=R 0 q :=
      fun _ lo hi => f.grouped hr (f.upper_pair c lo hi)
    have core : R 0 y=d := by
      have this := hr d u v u v s rfl
      rw [yv.1] at this
      rcases yv.2.2.2 with hu|hu
      · rw [hu,pair y (by omega) (by omega)] at this; exact this
      · rw [hu] at this;exact this
    unfold ab at un
    have : (u+k= -2 ∧ m=0) ∨ (u+k=1 ∧ m=0) ∨
       ((u+k= -1 ∨ u+k=0) ∧ (m= -1 ∨ m=0 ∨ m=1)) := by omega
    rcases this with ⟨e,rfl⟩|⟨e,rfl⟩|⟨e,mm⟩
    · rw [e,Int.add_zero] at rg;exact Or.inl rg.symm
    · rw [e,Int.add_zero] at rg;exact Or.inr (Or.inl rg.symm)
    · have hg : R 0 (y+m)=g := by
        rcases e with l|l
        · rw [l,pair _ (by omega) (by omega)] at rg;exact rg
        · rw [l] at rg;exact rg
      rcases mm with rfl|rfl|rfl
      · exact Or.inr (Or.inr (Or.inl hg.symm))
      · rw [Int.add_zero,core] at hg;exact False.elim (ne hg)
      · exact Or.inr (Or.inr (Or.inr hg.symm))
  · let x := d-2-f.H
    refine ⟨R x (-2),R x 1,R (x-1) 0,R (x+1) 0,?_⟩
    intro g z _ l
    obtain ⟨ne,u,v,i,j,k,m,s,t,un,eq,_⟩ := l
    have seat : f.Seat d u v := by rcases s with s|s;exact s;omega
    have xu : u=x ∧ 1 ≤ x ∧ x<f.L ∧ (v= -1 ∨ v=0) := by
      unfold Seat at seat;unfold x;omega
    have rg := hr _ _ _ _ _ t eq
    rw [xu.1] at rg
    have pair : ∀ q, 0 ≤ q → q ≤ f.L → R q (-1)=R q 0 :=
      fun _ lo hi => f.grouped hr (f.lower_pair c lo hi)
    have core : R x 0=d := by
      have this := hr d u v u v s rfl
      rw [xu.1] at this
      rcases xu.2.2.2 with hv|hv
      · rw [hv,pair x (by omega) (by omega)] at this;exact this
      · rw [hv] at this;exact this
    unfold ab at un
    have : (v+m= -2 ∧ k=0) ∨ (v+m=1 ∧ k=0) ∨
       ((v+m= -1 ∨ v+m=0) ∧ (k= -1 ∨ k=0 ∨ k=1)) := by omega
    rcases this with ⟨e,rfl⟩|⟨e,rfl⟩|⟨e,mm⟩
    · rw [e,Int.add_zero] at rg;exact Or.inl rg.symm
    · rw [e,Int.add_zero] at rg;exact Or.inr (Or.inl rg.symm)
    · have hg : R (x+k) 0=g := by
        rcases e with l|l
        · rw [l,pair _ (by omega) (by omega)] at rg;exact rg
        · rw [l] at rg;exact rg
      rcases mm with rfl|rfl|rfl
      · exact Or.inr (Or.inr (Or.inl hg.symm))
      · rw [Int.add_zero,core] at hg;exact False.elim (ne hg)
      · exact Or.inr (Or.inr (Or.inr hg.symm))

theorem w3_new_color (h : W3Data n a) (c : Chart n a f) (hj : f.Height J)
    {p : Int} (hp : 5 ≤ p) (X : Int → Int) (d : Int) :
    ∃ u, ∀ g z, g < d → f.Link n J d g z → (X g-u+z)%p≠0 := by
  have select : ∀ g, ∃ z, ∀ v, f.Link n J d g v → (X g+v)%p=z := by
    intro g
    by_cases ex : ∃ v, f.Link n J d g v
    · obtain ⟨v,l⟩ := ex
      exact ⟨(X g+v)%p,fun i k => by rw [f.w3_link_unique h c hj k l]⟩
    · exact ⟨0,fun v l => False.elim (ex ⟨v,l⟩)⟩
  let F := fun g => (select g).choose
  obtain ⟨r,s,t,w,all⟩ := f.w3_four h c J d
  obtain ⟨u,lo,hi,fr,fs,ft,fw⟩ := avoid4 (F r) (F s) (F t) (F w)
  refine ⟨u,?_⟩
  intro g z lt link zero
  have hh : (X g+z)%p=F g := (select g).choose_spec z link
  have eq : (X g+z)%p=u%p :=
    Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (by rw [show X g+z-u=X g-u+z by omega];exact zero)
  rw [Int.emod_eq_of_lt lo (by omega),hh] at eq
  rcases all g z lt link with e|e|e|e <;> rw [e] at eq <;> omega

theorem w3_large_mod (h : W3Data n a) (c : Chart n a f) (hj : f.Height J)
    {p : Int} (hp : 5 ≤ p) : f.Solution n J p := by
  have aux : ∀ m : Nat, ∃ X : Int → Int, ∀ d g z : Int, d < (m:Int) → g < d →
      f.Link n J d g z → (X g-X d+z)%p≠0 := by
    intro m
    induction m with
    | zero =>
      refine ⟨fun _ => 0,?_⟩
      intro d g z u v l
      have := f.w3_link_bounds h c l
      omega
    | succ m ih =>
      obtain ⟨X,hx⟩ := ih
      obtain ⟨u,hu⟩ := f.w3_new_color h c hj hp X (m:Int)
      refine ⟨fun i => if i=m then u else X i,?_⟩
      intro d g z lt gd l
      dsimp only
      rw [ite_eq_right (show g≠(m:Int) by omega)]
      by_cases dm : d=m
      · rw [ite_eq_left dm]
        subst d
        exact hu g z gd l
      · rw [ite_eq_right dm]
        exact hx d g z (by omega) gd l
  obtain ⟨X,hx⟩ := aux (f.limit n).toNat
  refine ⟨X,?_⟩
  intro d g z l
  have := f.w3_link_bounds h c l
  rcases Int.lt_trichotomy d g with s|s|s
  · have rev := hx g d (-z) (by omega) s (f.reverse l)
    intro bad
    apply rev
    rw [show X d-X g+ -z= -(X g-X d+z) by omega]
    obtain ⟨k,hk⟩ := Int.dvd_of_emod_eq_zero bad
    exact Int.emod_eq_zero_of_dvd ⟨-k,by rw [hk,Int.mul_neg]⟩
  · exact False.elim (l.1 s)
  · exact hx d g z (by omega) s l

-- DEWide

theorem w3_well (h : W3Data n a) (c : Chart n a f) :
    WideWell (f.limit n).toNat (f.Forms n J) := by
  intro e he
  obtain ⟨d,g,z,lt,l,rfl⟩ := he
  have := f.w3_link_bounds h c l
  dsimp [code]
  omega

theorem w3_simple (h : W3Data n a) (c : Chart n a f) (hj : f.Height J) :
    Simple (f.Forms n J) := by
  intro e e' he he' contacts
  obtain ⟨d,g,z,lt,l,rfl⟩ := he
  obtain ⟨d',g',z',lt',l',rfl⟩ := he'
  have := f.w3_link_bounds h c l
  have := f.w3_link_bounds h c l'
  dsimp [code] at contacts
  have dg : d=d' ∧ g=g' := by omega
  rw [←dg.1,←dg.2] at l' ⊢
  rw [f.w3_link_unique h c hj l l']

theorem w3_local_all (h : W3Data n a) (c : Chart n a f) (hj : f.Height J) :
    Local (f.Forms n J) := by
  intro p hp
  have pp := hp.two_le
  have p0 : 0 < (p:ℤ) := by omega
  have q : f.Solution n J p := by
    by_cases p2 : p=2
    · subst p; exact f.mod_two c hj
    by_cases p3 : p=3
    · subst p; exact f.mod_three c hj
    have p4 : p≠4 := by intro e;rw [e] at hp; exact (by decide : ¬ Nat.Prime 4) hp
    exact f.w3_large_mod h c hj (by omega)
  obtain ⟨X,hX⟩ := q
  let Y := fun i : ℕ => (X i % (p:ℤ)).toNat
  refine ⟨1,Y,hp.not_dvd_one,?_⟩
  intro e he bad
  obtain ⟨d,g,z,lt,l,rfl⟩ := he
  have bounds := f.w3_link_bounds h c l
  rw [code_value] at bad
  have yd : (Y d.toNat:ℤ)=X d%p := by
    unfold Y
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)),
        Int.toNat_of_nonneg (show 0 ≤ d by omega)]
  have yg : (Y g.toNat:ℤ)=X g%p := by
    unfold Y
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)),
        Int.toNat_of_nonneg (show 0 ≤ g by omega)]
  have dd : (p:ℤ) ∣ ((Y g.toNat:ℤ)-(Y d.toNat:ℤ)+z) :=
    Int.natAbs_dvd_natAbs.mp (by rw [Int.natAbs_natCast];exact bad)
  have hz := Int.emod_eq_zero_of_dvd dd
  rw [yd,yg] at hz
  apply hX d g z l
  rw [Int.add_emod, Int.sub_emod]
  rw [Int.add_emod,Int.sub_emod,Int.emod_emod,Int.emod_emod] at hz
  exact hz

theorem w3_solve (gt : WideForms) (h : W3Data n a) (c : Chart n a f) (hj : f.Height J) :
    ∃ X, f.Translations n J X := by
  obtain ⟨p,x,_,sep,_,test⟩ := gt _ _ (f.w3_well h c) (f.w3_simple h c hj)
    f.matching (f.w3_local_all h c hj)
  let X := fun d : ℤ => (x d.toNat : ℤ)
  have run : ∀ d g z, d<g → f.Link n J d g z → Nat.Prime (X g-X d+z).natAbs := by
    intro d g z lt l
    have := test (code d g z) ⟨d,g,z,lt,l,rfl⟩
    rw [code_value] at this
    exact this
  refine ⟨X,?_,?_⟩
  · intro d g d0 lt up
    have := sep d.toNat g.toNat (by omega) (by omega)
    unfold X;omega
  · intro d g z l
    by_cases lt : d<g
    · exact run d g z lt l
    have := l.1
    have rev := run g d (-z) (by omega) (f.reverse l)
    rw [show X d-X g+ -z= -(X g-X d+z) by omega,Int.natAbs_neg] at rev
    exact rev

-- DEResult

theorem w3_separate (h : W3Data n a) (c : Chart n a f) (sol : f.Translations n J X)
    {d g x y u v : ℤ} (s : f.Member n d x y) (t : f.Member n g u v) (lt : d<g) :
    X d+f.off J d x y < X g+f.off J g u v := by
  have hd := f.w3_mem_bound h c s
  have hg := f.w3_mem_bound h c t
  have sep := sol.sep d g hd.1 lt hg.2
  have r1 := (f.tile_check c J s s).1
  have r2 := (f.tile_check c J t t).1
  unfold Range at r1 r2
  rcases c.spec with hw|⟨hw,_⟩ <;> omega

theorem w3_unique_label (h : W3Data n a) (c : Chart n a f) (sol : f.Translations n J X)
    {i j z : ℤ} (p : f.AtLabel n J X i z) (q : f.AtLabel n J X j z) : i=j := by
  obtain ⟨d,x,y,s,eq,ep⟩ := p
  obtain ⟨g,u,v,t,eq',eqz⟩ := q
  rcases lt_trichotomy d g with lt|e|gt
  · have := f.w3_separate h c sol s t lt
    omega
  · subst g
    have val := (f.tile_check c J s t).2.1 (by omega)
    rw [←eq,←eq',val.1,val.2]
  · have := f.w3_separate h c sol t s gt
    omega

theorem w3_prime_edge (h : W3Data n a) (c : Chart n a f) (sol : f.Translations n J X)
    {i j z w s : ℤ} (p : f.AtLabel n J X i z) (q : f.AtLabel n J X j w)
    (step : s=1 ∨ s=a) (move : (i+s)%n=j) : Nat.Prime (w-z).natAbs := by
  obtain ⟨d,x,y,src,eq,ep⟩ := p
  obtain ⟨g,u,v,tgt,eq',eqz⟩ := q
  have lift : ∃ l m, ab l+ab m=1 ∧ f.rep n u v=f.rep n (x+l) (y+m) := by
    rw [eq',←move,←eq]
    unfold rep
    rw [Int.emod_add_emod]
    rcases step with rfl|rfl
    · exact ⟨1,0,by decide,by rw [Int.add_zero,show x-f.e*f.a*y+1=x+1-f.e*f.a*y by omega]⟩
    · refine ⟨0,-f.e,?_,?_⟩
      · rcases c.valid.1.sign with he|he <;> rw [he] <;> decide
      · rw [c.dim]
        congr 1
        rcases c.valid.1.sign with he|he <;> rw [he] <;> grind only
  obtain ⟨l,m,unit,edge⟩ := lift
  rw [←eqz,←ep]
  by_cases dg : d=g
  · subst g
    obtain ⟨hu,hv⟩ := f.w3_same_block h c src tgt unit edge
    have adj : ab (u-x)+ab (v-y)=1 := by
      rw [show u-x=l by omega,show v-y=m by omega];exact unit
    have ok := ((f.tile_check c J src tgt).2.2 adj).1
    rw [show X d+f.off J d u v-(X d+f.off J d x y)=f.off J d u v-f.off J d x y by omega]
    exact small_prime ok
  · have link : f.Link n J d g (f.off J g u v-f.off J d x y) :=
      ⟨dg,x,y,u,v,l,m,src,tgt,unit,edge,rfl⟩
    rw [show X g+f.off J g u v-(X d+f.off J d x y)=X g-X d+(f.off J g u v-f.off J d x y) by omega]
    exact sol.test _ _ _ link

theorem w3_realize {n a : ℕ} (h : W3Data n a) (c : Chart n a f)
    (sol : f.Translations n J X) : PD n a := by
  have hn := h.npos
  have hb := h.low;have hu := h.high
  let _ : NeZero n := ⟨by omega⟩
  have lab : ∀ x : ZMod n, ∃ z, f.AtLabel n J X x.val z := by
    intro x
    have := ZMod.val_lt x
    obtain ⟨d,i,j,md,e⟩ := f.mem_exists n (r:=x.val) (by omega) (by omega)
    exact ⟨_,d,i,j,md,e,rfl⟩
  refine ⟨fun x => (lab x).choose,?_,?_⟩
  · intro x y eq
    have hx := (lab x).choose_spec
    have hy := (lab y).choose_spec
    change (lab x).choose=(lab y).choose at eq
    rw [eq] at hx
    have := f.w3_unique_label h c sol hx hy
    exact ZMod.val_injective _ (by omega)
  · intro x s hs
    apply f.w3_prime_edge (s:=s) h c sol (lab x).choose_spec (lab (x+s)).choose_spec (by omega)
    rw [ZMod.val_add,ZMod.val_natCast,Nat.mod_eq_of_lt (show s<n by omega)]
    rw [Int.natCast_emod,Int.natCast_add]

end DoubleEven.Frame
