import DELink

namespace DoubleEven.Frame
variable (f : Frame) {n a b : Int} {J : Int → Int → Int}

def Ranking (n : Int) (R : Int → Int → Int) : Prop :=
  ∀ d x y u v, f.Member n d x y → f.rep n x y=f.rep n u v → R u v=d

theorem rank_exists (h : Hyp n a b) (c : Chart n a f) : ∃ R, f.Ranking n R := by
  have hn:=h.npos
  have aux : ∀ u v, ∃ d, ∀ k x y, f.Member n k x y → f.rep n x y=f.rep n u v → d=k := by
    intro u v
    obtain ⟨d,x,y,m,e⟩ := f.mem_exists n
      (show 0 ≤ f.rep n u v from Int.emod_nonneg _ (by omega))
      (Int.emod_lt_of_pos _ (by omega))
    exact ⟨d,fun k i j m' e' => (f.mem_inj c m m' (e.trans e'.symm)).1⟩
  exact ⟨fun u v => (aux u v).choose,fun d x y u v => (aux u v).choose_spec d x y⟩

theorem grouped {R : Int → Int → Int} (hr : f.Ranking n R) {x y u v : Int}
    (h : f.Together n (f.rep n x y) (f.rep n u v)) : R x y=R u v := by
  obtain ⟨d,i,j,k,m,p,q,r,s⟩ := h
  exact (hr _ _ _ _ _ (Or.inl p) r).trans (hr _ _ _ _ _ (Or.inl q) s).symm

theorem four (h : Hyp n a b) (c : Chart n a f) (J : Int → Int → Int) (d : Int) :
    ∃ r s t w, ∀ g z, g < d → f.Link n J d g z → g=r ∨ g=s ∨ g=t ∨ g=w := by
  obtain ⟨R,hr⟩ := f.rank_exists h c
  have hh := c.valid.1.h2;have hl := c.valid.1.l2
  by_cases tiny : d<2
  · refine ⟨0,0,0,0,?_⟩
    intro g z gd l
    have := f.link_bounds h c l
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

theorem avoid4 (u v w x : Int) :
    ∃ z : Int, 0 ≤ z ∧ z ≤ 4 ∧ z≠u ∧ z≠v ∧ z≠w ∧ z≠x := by
  have aux : ∀ i : Int, (∃ z : Int, 0 ≤ z ∧ z ≤ 4 ∧ z≠u ∧ z≠v ∧ z≠w ∧ z≠x) ∨
      (0 ≤ i → i ≤ 4 → i=u ∨ i=v ∨ i=w ∨ i=x) := by
    intro i
    by_cases h : 0 ≤ i ∧ i ≤ 4 ∧ i≠u ∧ i≠v ∧ i≠w ∧ i≠x
    · exact Or.inl ⟨i,h⟩
    · exact Or.inr (by omega)
  rcases aux 0 with h|h0;exact h
  rcases aux 1 with h|h1;exact h
  rcases aux 2 with h|h2;exact h
  rcases aux 3 with h|h3;exact h
  rcases aux 4 with h|h4;exact h
  have := h0 (by decide) (by decide)
  have := h1 (by decide) (by decide)
  have := h2 (by decide) (by decide)
  have := h3 (by decide) (by decide)
  have := h4 (by decide) (by decide)
  exfalso
  omega

theorem new_color (h : Hyp n a b) (c : Chart n a f) (hj : f.Height J)
    {p : Int} (hp : 5 ≤ p) (X : Int → Int) (d : Int) :
    ∃ u, ∀ g z, g < d → f.Link n J d g z → (X g-u+z)%p≠0 := by
  have select : ∀ g, ∃ z, ∀ v, f.Link n J d g v → (X g+v)%p=z := by
    intro g
    by_cases ex : ∃ v, f.Link n J d g v
    · obtain ⟨v,l⟩ := ex
      exact ⟨(X g+v)%p,fun i k => by rw [f.link_unique h c hj k l]⟩
    · exact ⟨0,fun v l => False.elim (ex ⟨v,l⟩)⟩
  let F := fun g => (select g).choose
  obtain ⟨r,s,t,w,all⟩ := f.four h c J d
  obtain ⟨u,lo,hi,fr,fs,ft,fw⟩ := avoid4 (F r) (F s) (F t) (F w)
  refine ⟨u,?_⟩
  intro g z lt link zero
  have hh : (X g+z)%p=F g := (select g).choose_spec z link
  have eq : (X g+z)%p=u%p :=
    Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (by rw [show X g+z-u=X g-u+z by omega];exact zero)
  rw [Int.emod_eq_of_lt lo (by omega),hh] at eq
  rcases all g z lt link with e|e|e|e <;> rw [e] at eq <;> omega

theorem large_mod (h : Hyp n a b) (c : Chart n a f) (hj : f.Height J)
    {p : Int} (hp : 5 ≤ p) : f.Solution n J p := by
  have aux : ∀ m : Nat, ∃ X : Int → Int, ∀ d g z : Int, d < (m:Int) → g < d →
      f.Link n J d g z → (X g-X d+z)%p≠0 := by
    intro m
    induction m with
    | zero =>
      refine ⟨fun _ => 0,?_⟩
      intro d g z u v l
      have := f.link_bounds h c l
      omega
    | succ m ih =>
      obtain ⟨X,hx⟩ := ih
      obtain ⟨u,hu⟩ := f.new_color h c hj hp X (m:Int)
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
  have := f.link_bounds h c l
  rcases Int.lt_trichotomy d g with s|s|s
  · have rev := hx g d (-z) (by omega) s (f.reverse l)
    intro bad
    apply rev
    rw [show X d-X g+ -z= -(X g-X d+z) by omega]
    obtain ⟨k,hk⟩ := Int.dvd_of_emod_eq_zero bad
    exact Int.emod_eq_zero_of_dvd ⟨-k,by rw [hk,Int.mul_neg]⟩
  · exact False.elim (l.1 s)
  · exact hx d g z (by omega) s l

end DoubleEven.Frame
