import DEWide

namespace DoubleEven
open ColumnTransfer OddHeight

theorem small_prime {z : ℤ} (hs : SmallPrime (ab z)) : Nat.Prime z.natAbs := by
  unfold SmallPrime ab at hs
  rcases hs with h|h|h|h|h|h|h
  · rw [show z.natAbs=2 by omega];decide
  · rw [show z.natAbs=3 by omega];decide
  · rw [show z.natAbs=5 by omega];decide
  · rw [show z.natAbs=7 by omega];decide
  · rw [show z.natAbs=11 by omega];decide
  · rw [show z.natAbs=13 by omega];decide
  · rw [show z.natAbs=17 by omega];decide

namespace Frame
variable (f : Frame) {n a b : ℤ} {J : ℤ → ℤ → ℤ} {X : ℤ → ℤ}

def AtLabel (n : ℤ) (J : ℤ → ℤ → ℤ) (X : ℤ → ℤ) (r z : ℤ) :=
  ∃ d x y, f.Member n d x y ∧ f.rep n x y=r ∧ X d+f.off J d x y=z

theorem separate (h : Hyp n a b) (c : Chart n a f) (sol : f.Translations n J X)
    {d g x y u v : ℤ} (s : f.Member n d x y) (t : f.Member n g u v) (lt : d<g) :
    X d+f.off J d x y < X g+f.off J g u v := by
  have hd := f.mem_bound h c s
  have hg := f.mem_bound h c t
  have sep := sol.sep d g hd.1 lt hg.2
  have r1 := (f.tile_check c J s s).1
  have r2 := (f.tile_check c J t t).1
  unfold Range at r1 r2
  rcases c.spec with hw|⟨hw,_⟩ <;> omega

theorem unique_label (h : Hyp n a b) (c : Chart n a f) (sol : f.Translations n J X)
    {i j z : ℤ} (p : f.AtLabel n J X i z) (q : f.AtLabel n J X j z) : i=j := by
  obtain ⟨d,x,y,s,eq,ep⟩ := p
  obtain ⟨g,u,v,t,eq',eqz⟩ := q
  rcases lt_trichotomy d g with lt|e|gt
  · have := f.separate h c sol s t lt
    omega
  · subst g
    have val := (f.tile_check c J s t).2.1 (by omega)
    rw [←eq,←eq',val.1,val.2]
  · have := f.separate h c sol t s gt
    omega

theorem prime_edge (h : Hyp n a b) (c : Chart n a f) (sol : f.Translations n J X)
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
    obtain ⟨hu,hv⟩ := f.same_block h c src tgt unit edge
    have adj : ab (u-x)+ab (v-y)=1 := by
      rw [show u-x=l by omega,show v-y=m by omega];exact unit
    have ok := ((f.tile_check c J src tgt).2.2 adj).1
    rw [show X d+f.off J d u v-(X d+f.off J d x y)=f.off J d u v-f.off J d x y by omega]
    exact small_prime ok
  · have link : f.Link n J d g (f.off J g u v-f.off J d x y) :=
      ⟨dg,x,y,u,v,l,m,src,tgt,unit,edge,rfl⟩
    rw [show X g+f.off J g u v-(X d+f.off J d x y)=X g-X d+(f.off J g u v-f.off J d x y) by omega]
    exact sol.test _ _ _ link

theorem realize {n a b : ℕ} (h : Hyp n a b) (c : Chart n a f)
    (sol : f.Translations n J X) : PD n a := by
  have hn := h.npos
  have hb := h.order;have hu := h.high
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
    have := f.unique_label h c sol hx hy
    exact ZMod.val_injective _ (by omega)
  · intro x s hs
    apply f.prime_edge (s:=s) h c sol (lab x).choose_spec (lab (x+s)).choose_spec (by omega)
    rw [ZMod.val_add,ZMod.val_natCast,Nat.mod_eq_of_lt (show s<n by omega)]
    rw [Int.natCast_emod,Int.natCast_add]

end Frame

theorem of_hyp (gt : WideForms) {n a b : ℕ} (h : Hyp n a b) : PD n a := by
  obtain ⟨f,J,c,hj⟩ := h.full_height
  obtain ⟨X,hX⟩ := f.solve gt h c hj
  exact f.realize h c hX

/-- The requested graph in the original coordinates. -/
theorem double_even (gt : WideForms) {n a b : ℕ}
    (hn : n%2=1) (ha : a%2=0) (hb : b%2=0)
    (lo : 8 ≤ a) (ord : a ≤ b) (hi : 2*b+5 ≤ n)
    (inv : a*b ≡ 1 [MOD n] ∨ a*b+1 ≡ 0 [MOD n]) : PD n a := by
  apply of_hyp (b:=b) gt
  refine ⟨by omega,by omega,by omega,by omega,by omega,by omega,?_⟩
  rcases inv with plus|minus
  · obtain ⟨k,hk⟩ := Nat.modEq_iff_dvd.mp plus
    rw [Int.natCast_mul,Int.natCast_one] at hk
    exact ⟨-k,Or.inl (by grind only)⟩
  · obtain ⟨k,hk⟩ := Nat.modEq_iff_dvd.mp minus
    rw [Int.natCast_add,Int.natCast_mul,Int.natCast_one,Int.natCast_zero] at hk
    exact ⟨-k,Or.inr (by grind only)⟩

theorem signed_of_pd {n a : ℕ} (hp : PD n a) :
    ∃ F : ZMod n → ℤ, Function.Injective F ∧
      ∀ x s : ZMod n, (s=1 ∨ s= -1 ∨ s=(a:ZMod n) ∨ s= -(a:ZMod n)) →
      Nat.Prime (F (x+s)-F x).natAbs := by
  obtain ⟨F,inj,run⟩ := hp
  refine ⟨F,inj,?_⟩
  have rev (x : ZMod n) (s : ℕ) (hs : s=1 ∨ s=a) :
      Nat.Prime (F (x+ -(s:ZMod n))-F x).natAbs := by
    have := run (x+ -(s:ZMod n)) s hs
    rw [neg_add_cancel_right] at this
    rw [show F (x+ -(s:ZMod n))-F x= -(F x-F (x+ -(s:ZMod n))) by omega,Int.natAbs_neg]
    exact this
  intro x s hs
  rcases hs with rfl|rfl|rfl|rfl
  · simpa using run x 1 (Or.inl rfl)
  · simpa using rev x 1 (Or.inl rfl)
  · exact run x a (Or.inr rfl)
  · exact rev x a (Or.inr rfl)

/-- The same function works for both signs of both steps. -/
theorem double_even_signed (gt : WideForms) {n a b : ℕ}
    (hn : n%2=1) (ha : a%2=0) (hb : b%2=0)
    (lo : 8 ≤ a) (ord : a ≤ b) (hi : 2*b+5 ≤ n)
    (inv : (a:ZMod n)*(b:ZMod n)=1 ∨ (a:ZMod n)*(b:ZMod n)= -1) :
    ∃ F : ZMod n → ℤ, Function.Injective F ∧
      ∀ x s : ZMod n, (s=1 ∨ s= -1 ∨ s=(a:ZMod n) ∨ s= -(a:ZMod n)) →
      Nat.Prime (F (x+s)-F x).natAbs := by
  apply signed_of_pd
  apply double_even gt hn ha hb lo ord hi
  rcases inv with hp|hm
  · left
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mp (by rw [Nat.cast_mul,Nat.cast_one,hp])
  · right
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mp
      (by rw [Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_zero,hm,neg_add_cancel])

end DoubleEven
