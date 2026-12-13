import DEProfile
set_option linter.unusedSimpArgs false
namespace DoubleEven.Frame
variable (f : Frame)

def U (x y z : Int) : Prop :=
  -1 ≤ x ∧ x ≤ 0 ∧ 0 ≤ y ∧ y ≤ f.H ∧ z = -x+f.s y

def V (x y z : Int) : Prop :=
  0 ≤ x ∧ x ≤ f.L ∧ -1 ≤ y ∧ y ≤ 0 ∧ z = f.t x+y

def Band (x y z : Int) : Prop := f.U x y z ∨ f.V x y z

def Fits (X Y Z : Int) : Prop := ∀ x y z u v r, f.Band x y z → f.Band u v r →
    ab (r+Z-z) ≤ ab (u+X-x)+ab (v+Y-y)

theorem rangeS (h : f.Common) {y : Int} (hl : 0 ≤ y) (hu : y ≤ f.H) :
    -y ≤ f.s y ∧ f.s y ≤ y ∧ f.S+y-f.H ≤ f.s y ∧ f.s y ≤ f.S+f.H-y := by
  have h1 := h.sLip 0 y (by omega) hl hu
  have h2 := h.sLip y f.H hl hu (by omega)
  rw [h.s0] at h1
  rw [h.sH] at h2
  omega

theorem rangeT (h : f.Common) {x : Int} (hl : 0 ≤ x) (hu : x ≤ f.L) :
    0 ≤ f.t x ∧ f.t x ≤ x ∧ f.T+x-f.L ≤ f.t x ∧ f.t x ≤ f.T := by
  have h1 := h.tLip 0 x (by omega) hl hu
  have h2 := h.tLip x f.L hl hu (by omega)
  have h3 := h.mono 0 x (by omega) hl hu
  have h4 := h.mono x f.L hl hu (by omega)
  rw [h.t0] at h1 h3
  rw [h.tL] at h2 h4
  omega

theorem pairS (h : f.Common) {i j : Int} (hi : 0 ≤ i) (hi' : i ≤ f.H)
    (hj : 0 ≤ j) (hj' : j ≤ f.H) :
    (i ≤ j ∧ i-j ≤ f.s j-f.s i ∧ f.s j-f.s i ≤ j-i) ∨
    (j ≤ i ∧ j-i ≤ f.s i-f.s j ∧ f.s i-f.s j ≤ i-j) := by
  rcases Int.le_total i j with h'|h'
  · exact Or.inl ⟨h',h.sLip i j hi h' hj'⟩
  · exact Or.inr ⟨h',h.sLip j i hj h' hi'⟩

theorem pairT (h : f.Common) {i j : Int} (hi : 0 ≤ i) (hi' : i ≤ f.L)
    (hj : 0 ≤ j) (hj' : j ≤ f.L) :
    (i ≤ j ∧ 0 ≤ f.t j-f.t i ∧ f.t j-f.t i ≤ j-i) ∨
    (j ≤ i ∧ 0 ≤ f.t i-f.t j ∧ f.t i-f.t j ≤ i-j) := by
  rcases Int.le_total i j with h'|h'
  · have := h.mono i j hi h' hj'
    exact Or.inl ⟨h',by omega,(h.tLip i j hi h' hj').2⟩
  · have := h.mono j i hj h' hi'
    exact Or.inr ⟨h',by omega,(h.tLip j i hj h' hi').2⟩

theorem onedim (h : f.Common) (hs : f.UnitCase) {i : Int}
    (hi : 0 ≤ i) (hi' : i ≤ f.H) :
    (i=0 ∧ f.s i=0 ∨ 1 ≤ i ∧ 2-i ≤ f.s i) ∧
    (i=f.H ∧ f.s i=f.S ∨ i<f.H ∧ f.s (f.H-1)-(f.H-1-i) ≤ f.s i ∧
        f.s i ≤ f.s (f.H-1)+(f.H-1-i)) := by
  have h1 := h.h2
  constructor
  · by_cases h0 : i=0
    · exact Or.inl ⟨h0,h0.symm ▸ h.s0⟩
    have := h.sLip 1 i (by omega) (by omega) hi'
    rw [hs.s1] at this
    omega
  · by_cases h0 : i=f.H
    · exact Or.inl ⟨h0,h0.symm ▸ h.sH⟩
    have := h.sLip i (f.H-1) hi (by omega) (by omega)
    omega

theorem rect {r x y : Int} (proof : ∀ m n : Int, x ≤ m → -x ≤ m → y ≤ n → -y ≤ n →
    r ≤ m+n ∧ -r ≤ m+n) : ab r ≤ ab x + ab y := by
  obtain ⟨p,q⟩ := proof (ab x) (ab y) (ab_ge x).1 (ab_ge x).2 (ab_ge y).1 (ab_ge y).2
  unfold ab at *
  omega

set_option maxHeartbeats 1600000
theorem self (h : f.Common) : f.Fits (0) (0) (0) := by
  intro x y z u v r h1 h2
  have hL := h.l2
  have hH := h.h2
  have hw := h.w1
  have he := h.sign
  have lim := f.limits h

  apply rect
  intro mx my mx1 mx2 my1 my2
  try dsimp only [A, B, a, C, l] at mx1 mx2 my1 my2 ⊢
  rcases h1 with h1|h1 <;> rcases h2 with h2|h2
  · obtain ⟨x0,x1,y0,y1,hz⟩ := h1
    have bz := f.rangeS h y0 y1
    obtain ⟨u0,u1,v0,v1,hr⟩ := h2
    have br := f.rangeS h v0 v1
    have bb := f.pairS h y0 y1 v0 v1
    omega
  · obtain ⟨x0,x1,y0,y1,hz⟩ := h1
    have bz := f.rangeS h y0 y1
    obtain ⟨u0,u1,v0,v1,hr⟩ := h2
    have br := f.rangeT h u0 u1
    omega
  · obtain ⟨x0,x1,y0,y1,hz⟩ := h1
    have bz := f.rangeT h x0 x1
    obtain ⟨u0,u1,v0,v1,hr⟩ := h2
    have br := f.rangeS h v0 v1
    omega
  · obtain ⟨x0,x1,y0,y1,hz⟩ := h1
    have bz := f.rangeT h x0 x1
    obtain ⟨u0,u1,v0,v1,hr⟩ := h2
    have br := f.rangeT h u0 u1
    have bb := f.pairT h x0 x1 u0 u1
    omega

theorem along (h : f.Common) : f.Fits (-f.l) (f.C) (f.B) := by
  intro x y z u v r h1 h2
  have hL := h.l2
  have hH := h.h2
  have hw := h.w1
  have he := h.sign
  have lim := f.limits h

  apply rect
  intro mx my mx1 mx2 my1 my2
  try dsimp only [A, B, a, C, l] at mx1 mx2 my1 my2 ⊢
  rcases h1 with h1|h1 <;> rcases h2 with h2|h2
  · obtain ⟨x0,x1,y0,y1,hz⟩ := h1
    have bz := f.rangeS h y0 y1
    obtain ⟨u0,u1,v0,v1,hr⟩ := h2
    have br := f.rangeS h v0 v1
    have bb := f.pairS h y0 y1 v0 v1
    omega
  · obtain ⟨x0,x1,y0,y1,hz⟩ := h1
    have bz := f.rangeS h y0 y1
    obtain ⟨u0,u1,v0,v1,hr⟩ := h2
    have br := f.rangeT h u0 u1
    omega
  · obtain ⟨x0,x1,y0,y1,hz⟩ := h1
    have bz := f.rangeT h x0 x1
    obtain ⟨u0,u1,v0,v1,hr⟩ := h2
    have br := f.rangeS h v0 v1
    omega
  · obtain ⟨x0,x1,y0,y1,hz⟩ := h1
    have bz := f.rangeT h x0 x1
    obtain ⟨u0,u1,v0,v1,hr⟩ := h2
    have br := f.rangeT h u0 u1
    have bb := f.pairT h x0 x1 u0 u1
    omega

theorem first_neg (h : f.Common) (hs : f.First) : f.Fits (f.a+f.l) (f.e-f.C) (f.A-f.B) := by
  intro x y z u v r h1 h2
  have hL := h.l2
  have hH := h.h2
  have hw := h.w1
  have he := h.sign
  have lim := f.limits h
  obtain ⟨ww,ss,tt,dd,ff,hh⟩ := hs
  apply rect
  intro mx my mx1 mx2 my1 my2
  try dsimp only [A, B, a, C, l] at mx1 mx2 my1 my2 ⊢
  rcases h1 with h1|h1 <;> rcases h2 with h2|h2
  · obtain ⟨x0,x1,y0,y1,hz⟩ := h1
    have bz := f.rangeS h y0 y1
    have az := ff _ y0 y1
    obtain ⟨u0,u1,v0,v1,hr⟩ := h2
    have br := f.rangeS h v0 v1
    have ar := ff _ v0 v1
    have bb := f.pairS h y0 y1 v0 v1
    omega
  · obtain ⟨x0,x1,y0,y1,hz⟩ := h1
    have bz := f.rangeS h y0 y1
    have az := ff _ y0 y1
    obtain ⟨u0,u1,v0,v1,hr⟩ := h2
    have br := f.rangeT h u0 u1
    rcases hh with hh|⟨hh,ee,tt2⟩
    · omega
    have ar := tt2 u u0 u1
    omega
  · obtain ⟨x0,x1,y0,y1,hz⟩ := h1
    have bz := f.rangeT h x0 x1
    obtain ⟨u0,u1,v0,v1,hr⟩ := h2
    have br := f.rangeS h v0 v1
    have ar := ff _ v0 v1
    rcases hh with hh|⟨hh,ee,tt2⟩
    · omega
    have az := tt2 x x0 x1
    omega
  · obtain ⟨x0,x1,y0,y1,hz⟩ := h1
    have bz := f.rangeT h x0 x1
    obtain ⟨u0,u1,v0,v1,hr⟩ := h2
    have br := f.rangeT h u0 u1
    have bb := f.pairT h x0 x1 u0 u1
    rcases hh with hh|⟨hh,ee,tt2⟩
    · omega
    have az := tt2 x x0 x1
    have ar := tt2 u u0 u1
    omega

theorem first_0 (h : f.Common) (hs : f.First) : f.Fits (f.a) (f.e) (f.A) := by
  intro x y z u v r h1 h2
  have hL := h.l2
  have hH := h.h2
  have hw := h.w1
  have he := h.sign
  have lim := f.limits h
  obtain ⟨ww,ss,tt,dd,ff,hh⟩ := hs
  apply rect
  intro mx my mx1 mx2 my1 my2
  try dsimp only [A, B, a, C, l] at mx1 mx2 my1 my2 ⊢
  rcases h1 with h1|h1 <;> rcases h2 with h2|h2
  · obtain ⟨x0,x1,y0,y1,hz⟩ := h1
    have bz := f.rangeS h y0 y1
    have az := ff _ y0 y1
    obtain ⟨u0,u1,v0,v1,hr⟩ := h2
    have br := f.rangeS h v0 v1
    have ar := ff _ v0 v1
    have bb := f.pairS h y0 y1 v0 v1
    omega
  · obtain ⟨x0,x1,y0,y1,hz⟩ := h1
    have bz := f.rangeS h y0 y1
    have az := ff _ y0 y1
    obtain ⟨u0,u1,v0,v1,hr⟩ := h2
    have br := f.rangeT h u0 u1
    rcases hh with hh|⟨hh,ee,tt2⟩
    · omega
    have ar := tt2 u u0 u1
    omega
  · obtain ⟨x0,x1,y0,y1,hz⟩ := h1
    have bz := f.rangeT h x0 x1
    obtain ⟨u0,u1,v0,v1,hr⟩ := h2
    have br := f.rangeS h v0 v1
    have ar := ff _ v0 v1
    rcases hh with hh|⟨hh,ee,tt2⟩
    · omega
    have az := tt2 x x0 x1
    omega
  · obtain ⟨x0,x1,y0,y1,hz⟩ := h1
    have bz := f.rangeT h x0 x1
    obtain ⟨u0,u1,v0,v1,hr⟩ := h2
    have br := f.rangeT h u0 u1
    have bb := f.pairT h x0 x1 u0 u1
    rcases hh with hh|⟨hh,ee,tt2⟩
    · omega
    have az := tt2 x x0 x1
    have ar := tt2 u u0 u1
    omega

theorem first_1 (h : f.Common) (hs : f.First) : f.Fits (f.a-1*f.l) (f.e+1*f.C) (f.A+1*f.B) := by
  intro x y z u v r h1 h2
  have hL := h.l2
  have hH := h.h2
  have hw := h.w1
  have he := h.sign
  have lim := f.limits h
  obtain ⟨ww,ss,tt,dd,ff,hh⟩ := hs
  apply rect
  intro mx my mx1 mx2 my1 my2
  try dsimp only [A, B, a, C, l] at mx1 mx2 my1 my2 ⊢
  rcases h1 with h1|h1 <;> rcases h2 with h2|h2
  · obtain ⟨x0,x1,y0,y1,hz⟩ := h1
    have bz := f.rangeS h y0 y1
    have az := ff _ y0 y1
    obtain ⟨u0,u1,v0,v1,hr⟩ := h2
    have br := f.rangeS h v0 v1
    have ar := ff _ v0 v1
    have bb := f.pairS h y0 y1 v0 v1
    omega
  · obtain ⟨x0,x1,y0,y1,hz⟩ := h1
    have bz := f.rangeS h y0 y1
    have az := ff _ y0 y1
    obtain ⟨u0,u1,v0,v1,hr⟩ := h2
    have br := f.rangeT h u0 u1
    rcases hh with hh|⟨hh,ee,tt2⟩
    · omega
    have ar := tt2 u u0 u1
    omega
  · obtain ⟨x0,x1,y0,y1,hz⟩ := h1
    have bz := f.rangeT h x0 x1
    obtain ⟨u0,u1,v0,v1,hr⟩ := h2
    have br := f.rangeS h v0 v1
    have ar := ff _ v0 v1
    rcases hh with hh|⟨hh,ee,tt2⟩
    · omega
    have az := tt2 x x0 x1
    omega
  · obtain ⟨x0,x1,y0,y1,hz⟩ := h1
    have bz := f.rangeT h x0 x1
    obtain ⟨u0,u1,v0,v1,hr⟩ := h2
    have br := f.rangeT h u0 u1
    have bb := f.pairT h x0 x1 u0 u1
    rcases hh with hh|⟨hh,ee,tt2⟩
    · omega
    have az := tt2 x x0 x1
    have ar := tt2 u u0 u1
    omega

theorem first_2 (lEven : f.L % 2 = 0) (wOdd : f.w % 2 = 1) (h : f.Common) (hs : f.First) : f.Fits (f.a-2*f.l) (f.e+2*f.C) (f.A+2*f.B) := by
  intro x y z u v r h1 h2
  have hL := h.l2
  have hH := h.h2
  have hw := h.w1
  have he := h.sign
  have lim := f.limits h
  obtain ⟨ww,ss,tt,dd,ff,hh⟩ := hs
  apply rect
  intro mx my mx1 mx2 my1 my2
  try dsimp only [A, B, a, C, l] at mx1 mx2 my1 my2 ⊢
  rcases h1 with h1|h1 <;> rcases h2 with h2|h2
  · obtain ⟨x0,x1,y0,y1,hz⟩ := h1
    have bz := f.rangeS h y0 y1
    have az := ff _ y0 y1
    obtain ⟨u0,u1,v0,v1,hr⟩ := h2
    have br := f.rangeS h v0 v1
    have ar := ff _ v0 v1
    have bb := f.pairS h y0 y1 v0 v1
    omega
  · obtain ⟨x0,x1,y0,y1,hz⟩ := h1
    have bz := f.rangeS h y0 y1
    have az := ff _ y0 y1
    obtain ⟨u0,u1,v0,v1,hr⟩ := h2
    have br := f.rangeT h u0 u1
    rcases hh with hh|⟨hh,ee,tt2⟩
    · omega
    have ar := tt2 u u0 u1
    omega
  · obtain ⟨x0,x1,y0,y1,hz⟩ := h1
    have bz := f.rangeT h x0 x1
    obtain ⟨u0,u1,v0,v1,hr⟩ := h2
    have br := f.rangeS h v0 v1
    have ar := ff _ v0 v1
    rcases hh with hh|⟨hh,ee,tt2⟩
    · omega
    have az := tt2 x x0 x1
    omega
  · obtain ⟨x0,x1,y0,y1,hz⟩ := h1
    have bz := f.rangeT h x0 x1
    obtain ⟨u0,u1,v0,v1,hr⟩ := h2
    have br := f.rangeT h u0 u1
    have bb := f.pairT h x0 x1 u0 u1
    rcases hh with hh|⟨hh,ee,tt2⟩
    · omega
    have az := tt2 x x0 x1
    have ar := tt2 u u0 u1
    omega

theorem second_neg (h : f.Common) (hs : f.Second) : f.Fits (f.a+f.l) (f.e-f.C) (f.A-f.B) := by
  intro x y z u v r h1 h2
  have hL := h.l2
  have hH := h.h2
  have hw := h.w1
  have he := h.sign
  have lim := f.limits h
  obtain ⟨ww,ll,hh,ee,ss,tt,dd,lo,hi,rm,ax⟩ := hs
  apply rect
  intro mx my mx1 mx2 my1 my2
  try dsimp only [A, B, a, C, l] at mx1 mx2 my1 my2 ⊢
  rcases h1 with h1|h1 <;> rcases h2 with h2|h2
  · obtain ⟨x0,x1,y0,y1,hz⟩ := h1
    have bz := f.rangeS h y0 y1
    obtain ⟨u0,u1,v0,v1,hr⟩ := h2
    have br := f.rangeS h v0 v1
    have bb := f.pairS h y0 y1 v0 v1
    omega
  · obtain ⟨x0,x1,y0,y1,hz⟩ := h1
    have bz := f.rangeS h y0 y1
    obtain ⟨u0,u1,v0,v1,hr⟩ := h2
    have br := f.rangeT h u0 u1
    omega
  · obtain ⟨x0,x1,y0,y1,hz⟩ := h1
    have bz := f.rangeT h x0 x1
    obtain ⟨u0,u1,v0,v1,hr⟩ := h2
    have br := f.rangeS h v0 v1
    omega
  · obtain ⟨x0,x1,y0,y1,hz⟩ := h1
    have bz := f.rangeT h x0 x1
    obtain ⟨u0,u1,v0,v1,hr⟩ := h2
    have br := f.rangeT h u0 u1
    have bb := f.pairT h x0 x1 u0 u1
    omega

theorem second_0 (h : f.Common) (hs : f.Second) : f.Fits (f.a) (f.e) (f.A) := by
  intro x y z u v r h1 h2
  have hL := h.l2
  have hH := h.h2
  have hw := h.w1
  have he := h.sign
  have lim := f.limits h
  obtain ⟨ww,ll,hh,ee,ss,tt,dd,lo,hi,rm,ax⟩ := hs
  apply rect
  intro mx my mx1 mx2 my1 my2
  try dsimp only [A, B, a, C, l] at mx1 mx2 my1 my2 ⊢
  rcases h1 with h1|h1 <;> rcases h2 with h2|h2
  · obtain ⟨x0,x1,y0,y1,hz⟩ := h1
    have bz := f.rangeS h y0 y1
    obtain ⟨u0,u1,v0,v1,hr⟩ := h2
    have br := f.rangeS h v0 v1
    have bb := f.pairS h y0 y1 v0 v1
    omega
  · obtain ⟨x0,x1,y0,y1,hz⟩ := h1
    have bz := f.rangeS h y0 y1
    obtain ⟨u0,u1,v0,v1,hr⟩ := h2
    have br := f.rangeT h u0 u1
    omega
  · obtain ⟨x0,x1,y0,y1,hz⟩ := h1
    have bz := f.rangeT h x0 x1
    obtain ⟨u0,u1,v0,v1,hr⟩ := h2
    have br := f.rangeS h v0 v1
    omega
  · obtain ⟨x0,x1,y0,y1,hz⟩ := h1
    have bz := f.rangeT h x0 x1
    obtain ⟨u0,u1,v0,v1,hr⟩ := h2
    have br := f.rangeT h u0 u1
    have bb := f.pairT h x0 x1 u0 u1
    omega

theorem second_1 (h : f.Common) (hs : f.Second) : f.Fits (f.a-1*f.l) (f.e+1*f.C) (f.A+1*f.B) := by
  intro x y z u v r h1 h2
  have hL := h.l2
  have hH := h.h2
  have hw := h.w1
  have he := h.sign
  have lim := f.limits h
  obtain ⟨ww,ll,hh,ee,ss,tt,dd,lo,hi,rm,ax⟩ := hs
  apply rect
  intro mx my mx1 mx2 my1 my2
  try dsimp only [A, B, a, C, l] at mx1 mx2 my1 my2 ⊢
  rcases h1 with h1|h1 <;> rcases h2 with h2|h2
  · obtain ⟨x0,x1,y0,y1,hz⟩ := h1
    have bz := f.rangeS h y0 y1
    obtain ⟨u0,u1,v0,v1,hr⟩ := h2
    have br := f.rangeS h v0 v1
    have bb := f.pairS h y0 y1 v0 v1
    omega
  · obtain ⟨x0,x1,y0,y1,hz⟩ := h1
    have bz := f.rangeS h y0 y1
    obtain ⟨u0,u1,v0,v1,hr⟩ := h2
    have br := f.rangeT h u0 u1
    have hlo := lo 0 u (by omega) u0 u1
    rw [h.t0] at hlo
    have hhi := hi 0 u (by omega) u0 u1
    rw [h.t0] at hhi
    omega
  · obtain ⟨x0,x1,y0,y1,hz⟩ := h1
    have bz := f.rangeT h x0 x1
    obtain ⟨u0,u1,v0,v1,hr⟩ := h2
    have br := f.rangeS h v0 v1
    have hlo := lo 0 x (by omega) x0 x1
    rw [h.t0] at hlo
    have hhi := hi 0 x (by omega) x0 x1
    rw [h.t0] at hhi
    omega
  · obtain ⟨x0,x1,y0,y1,hz⟩ := h1
    have bz := f.rangeT h x0 x1
    obtain ⟨u0,u1,v0,v1,hr⟩ := h2
    have br := f.rangeT h u0 u1
    have bb := f.pairT h x0 x1 u0 u1
    by_cases ord : u≤x
    · have hlo := lo u x u0 ord x1
      have hhi := hi u x u0 ord x1
      omega
    omega

theorem second_2 (h : f.Common) (hs : f.Second) : f.Fits (f.a-2*f.l) (f.e+2*f.C) (f.A+2*f.B) := by
  intro x y z u v r h1 h2
  have hL := h.l2
  have hH := h.h2
  have hw := h.w1
  have he := h.sign
  have lim := f.limits h
  obtain ⟨ww,ll,hh,ee,ss,tt,dd,lo,hi,rm,ax⟩ := hs
  apply rect
  intro mx my mx1 mx2 my1 my2
  try dsimp only [A, B, a, C, l] at mx1 mx2 my1 my2 ⊢
  rcases h1 with h1|h1 <;> rcases h2 with h2|h2
  · obtain ⟨x0,x1,y0,y1,hz⟩ := h1
    have bz := f.rangeS h y0 y1
    obtain ⟨u0,u1,v0,v1,hr⟩ := h2
    have br := f.rangeS h v0 v1
    have bb := f.pairS h y0 y1 v0 v1
    omega
  · obtain ⟨x0,x1,y0,y1,hz⟩ := h1
    have bz := f.rangeS h y0 y1
    obtain ⟨u0,u1,v0,v1,hr⟩ := h2
    have br := f.rangeT h u0 u1
    have hrm := rm 0 u (by omega) u0 u1
    rw [h.t0] at hrm
    have hax := ax 0 u (by omega) u0 u1
    rw [h.t0] at hax
    omega
  · obtain ⟨x0,x1,y0,y1,hz⟩ := h1
    have bz := f.rangeT h x0 x1
    obtain ⟨u0,u1,v0,v1,hr⟩ := h2
    have br := f.rangeS h v0 v1
    have hrm := rm 0 x (by omega) x0 x1
    rw [h.t0] at hrm
    have hax := ax 0 x (by omega) x0 x1
    rw [h.t0] at hax
    omega
  · obtain ⟨x0,x1,y0,y1,hz⟩ := h1
    have bz := f.rangeT h x0 x1
    obtain ⟨u0,u1,v0,v1,hr⟩ := h2
    have br := f.rangeT h u0 u1
    have bb := f.pairT h x0 x1 u0 u1
    by_cases ord : x≤u
    · have hrm := rm x u x0 ord u1
      have hax := ax x u x0 ord u1
      omega
    omega

theorem second_3 (h : f.Common) (hs : f.Second) : f.Fits (f.a-3*f.l) (f.e+3*f.C) (f.A+3*f.B) := by
  intro x y z u v r h1 h2
  have hL := h.l2
  have hH := h.h2
  have hw := h.w1
  have he := h.sign
  have lim := f.limits h
  obtain ⟨ww,ll,hh,ee,ss,tt,dd,lo,hi,rm,ax⟩ := hs
  apply rect
  intro mx my mx1 mx2 my1 my2
  try dsimp only [A, B, a, C, l] at mx1 mx2 my1 my2 ⊢
  rcases h1 with h1|h1 <;> rcases h2 with h2|h2
  · obtain ⟨x0,x1,y0,y1,hz⟩ := h1
    have bz := f.rangeS h y0 y1
    obtain ⟨u0,u1,v0,v1,hr⟩ := h2
    have br := f.rangeS h v0 v1
    have bb := f.pairS h y0 y1 v0 v1
    omega
  · obtain ⟨x0,x1,y0,y1,hz⟩ := h1
    have bz := f.rangeS h y0 y1
    obtain ⟨u0,u1,v0,v1,hr⟩ := h2
    have br := f.rangeT h u0 u1
    omega
  · obtain ⟨x0,x1,y0,y1,hz⟩ := h1
    have bz := f.rangeT h x0 x1
    obtain ⟨u0,u1,v0,v1,hr⟩ := h2
    have br := f.rangeS h v0 v1
    omega
  · obtain ⟨x0,x1,y0,y1,hz⟩ := h1
    have bz := f.rangeT h x0 x1
    obtain ⟨u0,u1,v0,v1,hr⟩ := h2
    have br := f.rangeT h u0 u1
    have bb := f.pairT h x0 x1 u0 u1
    omega

theorem unitcase_neg (h : f.Common) (hs : f.UnitCase) : f.Fits (f.a+f.l) (f.e-f.C) (f.A-f.B) := by
  intro x y z u v r h1 h2
  have hL := h.l2
  have hH := h.h2
  have hw := h.w1
  have he := h.sign
  have lim := f.limits h
  have ww:=hs.w; have ll:=hs.l6; have hh:=hs.h6; have mode:=hs.mode
  apply rect
  intro mx my mx1 mx2 my1 my2
  try dsimp only [A, B, a, C, l] at mx1 mx2 my1 my2 ⊢
  rcases h1 with h1|h1 <;> rcases h2 with h2|h2
  · obtain ⟨x0,x1,y0,y1,hz⟩ := h1
    have bz := f.rangeS h y0 y1
    have az := f.onedim h hs y0 y1
    obtain ⟨u0,u1,v0,v1,hr⟩ := h2
    have br := f.rangeS h v0 v1
    have ar := f.onedim h hs v0 v1
    have bb := f.pairS h y0 y1 v0 v1
    omega
  · obtain ⟨x0,x1,y0,y1,hz⟩ := h1
    have bz := f.rangeS h y0 y1
    have az := f.onedim h hs y0 y1
    obtain ⟨u0,u1,v0,v1,hr⟩ := h2
    have br := f.rangeT h u0 u1
    omega
  · obtain ⟨x0,x1,y0,y1,hz⟩ := h1
    have bz := f.rangeT h x0 x1
    obtain ⟨u0,u1,v0,v1,hr⟩ := h2
    have br := f.rangeS h v0 v1
    have ar := f.onedim h hs v0 v1
    omega
  · obtain ⟨x0,x1,y0,y1,hz⟩ := h1
    have bz := f.rangeT h x0 x1
    obtain ⟨u0,u1,v0,v1,hr⟩ := h2
    have br := f.rangeT h u0 u1
    have bb := f.pairT h x0 x1 u0 u1
    omega

theorem unitcase_0 (h : f.Common) (hs : f.UnitCase) : f.Fits (f.a) (f.e) (f.A) := by
  intro x y z u v r h1 h2
  have hL := h.l2
  have hH := h.h2
  have hw := h.w1
  have he := h.sign
  have lim := f.limits h
  have ww:=hs.w; have ll:=hs.l6; have hh:=hs.h6; have mode:=hs.mode
  apply rect
  intro mx my mx1 mx2 my1 my2
  try dsimp only [A, B, a, C, l] at mx1 mx2 my1 my2 ⊢
  rcases h1 with h1|h1 <;> rcases h2 with h2|h2
  · obtain ⟨x0,x1,y0,y1,hz⟩ := h1
    have bz := f.rangeS h y0 y1
    have az := f.onedim h hs y0 y1
    obtain ⟨u0,u1,v0,v1,hr⟩ := h2
    have br := f.rangeS h v0 v1
    have ar := f.onedim h hs v0 v1
    have bb := f.pairS h y0 y1 v0 v1
    omega
  · obtain ⟨x0,x1,y0,y1,hz⟩ := h1
    have bz := f.rangeS h y0 y1
    have az := f.onedim h hs y0 y1
    obtain ⟨u0,u1,v0,v1,hr⟩ := h2
    have br := f.rangeT h u0 u1
    omega
  · obtain ⟨x0,x1,y0,y1,hz⟩ := h1
    have bz := f.rangeT h x0 x1
    obtain ⟨u0,u1,v0,v1,hr⟩ := h2
    have br := f.rangeS h v0 v1
    have ar := f.onedim h hs v0 v1
    omega
  · obtain ⟨x0,x1,y0,y1,hz⟩ := h1
    have bz := f.rangeT h x0 x1
    obtain ⟨u0,u1,v0,v1,hr⟩ := h2
    have br := f.rangeT h u0 u1
    have bb := f.pairT h x0 x1 u0 u1
    omega

theorem unitcase_1 (h : f.Common) (hs : f.UnitCase) : f.Fits (f.a-1*f.l) (f.e+1*f.C) (f.A+1*f.B) := by
  intro x y z u v r h1 h2
  have hL := h.l2
  have hH := h.h2
  have hw := h.w1
  have he := h.sign
  have lim := f.limits h
  have ww:=hs.w; have ll:=hs.l6; have hh:=hs.h6; have mode:=hs.mode
  apply rect
  intro mx my mx1 mx2 my1 my2
  try dsimp only [A, B, a, C, l] at mx1 mx2 my1 my2 ⊢
  rcases h1 with h1|h1 <;> rcases h2 with h2|h2
  · obtain ⟨x0,x1,y0,y1,hz⟩ := h1
    have bz := f.rangeS h y0 y1
    have az := f.onedim h hs y0 y1
    obtain ⟨u0,u1,v0,v1,hr⟩ := h2
    have br := f.rangeS h v0 v1
    have ar := f.onedim h hs v0 v1
    have bb := f.pairS h y0 y1 v0 v1
    omega
  · obtain ⟨x0,x1,y0,y1,hz⟩ := h1
    have bz := f.rangeS h y0 y1
    have az := f.onedim h hs y0 y1
    obtain ⟨u0,u1,v0,v1,hr⟩ := h2
    have br := f.rangeT h u0 u1
    omega
  · obtain ⟨x0,x1,y0,y1,hz⟩ := h1
    have bz := f.rangeT h x0 x1
    obtain ⟨u0,u1,v0,v1,hr⟩ := h2
    have br := f.rangeS h v0 v1
    have ar := f.onedim h hs v0 v1
    omega
  · obtain ⟨x0,x1,y0,y1,hz⟩ := h1
    have bz := f.rangeT h x0 x1
    obtain ⟨u0,u1,v0,v1,hr⟩ := h2
    have br := f.rangeT h u0 u1
    have bb := f.pairT h x0 x1 u0 u1
    omega

theorem unitcase_2 (h : f.Common) (hs : f.UnitCase) : f.Fits (f.a-2*f.l) (f.e+2*f.C) (f.A+2*f.B) := by
  intro x y z u v r h1 h2
  have hL := h.l2
  have hH := h.h2
  have hw := h.w1
  have he := h.sign
  have lim := f.limits h
  have ww:=hs.w; have ll:=hs.l6; have hh:=hs.h6; have mode:=hs.mode
  apply rect
  intro mx my mx1 mx2 my1 my2
  try dsimp only [A, B, a, C, l] at mx1 mx2 my1 my2 ⊢
  rcases h1 with h1|h1 <;> rcases h2 with h2|h2
  · obtain ⟨x0,x1,y0,y1,hz⟩ := h1
    have bz := f.rangeS h y0 y1
    have az := f.onedim h hs y0 y1
    obtain ⟨u0,u1,v0,v1,hr⟩ := h2
    have br := f.rangeS h v0 v1
    have ar := f.onedim h hs v0 v1
    have bb := f.pairS h y0 y1 v0 v1
    omega
  · obtain ⟨x0,x1,y0,y1,hz⟩ := h1
    have bz := f.rangeS h y0 y1
    have az := f.onedim h hs y0 y1
    obtain ⟨u0,u1,v0,v1,hr⟩ := h2
    have br := f.rangeT h u0 u1
    omega
  · obtain ⟨x0,x1,y0,y1,hz⟩ := h1
    have bz := f.rangeT h x0 x1
    obtain ⟨u0,u1,v0,v1,hr⟩ := h2
    have br := f.rangeS h v0 v1
    have ar := f.onedim h hs v0 v1
    omega
  · obtain ⟨x0,x1,y0,y1,hz⟩ := h1
    have bz := f.rangeT h x0 x1
    obtain ⟨u0,u1,v0,v1,hr⟩ := h2
    have br := f.rangeT h u0 u1
    have bb := f.pairT h x0 x1 u0 u1
    omega

theorem unitcase_3 (h : f.Common) (hs : f.UnitCase) : f.Fits (f.a-3*f.l) (f.e+3*f.C) (f.A+3*f.B) := by
  intro x y z u v r h1 h2
  have hL := h.l2
  have hH := h.h2
  have hw := h.w1
  have he := h.sign
  have lim := f.limits h
  have ww:=hs.w; have ll:=hs.l6; have hh:=hs.h6; have mode:=hs.mode
  apply rect
  intro mx my mx1 mx2 my1 my2
  try dsimp only [A, B, a, C, l] at mx1 mx2 my1 my2 ⊢
  rcases h1 with h1|h1 <;> rcases h2 with h2|h2
  · obtain ⟨x0,x1,y0,y1,hz⟩ := h1
    have bz := f.rangeS h y0 y1
    have az := f.onedim h hs y0 y1
    obtain ⟨u0,u1,v0,v1,hr⟩ := h2
    have br := f.rangeS h v0 v1
    have ar := f.onedim h hs v0 v1
    have bb := f.pairS h y0 y1 v0 v1
    omega
  · obtain ⟨x0,x1,y0,y1,hz⟩ := h1
    have bz := f.rangeS h y0 y1
    have az := f.onedim h hs y0 y1
    obtain ⟨u0,u1,v0,v1,hr⟩ := h2
    have br := f.rangeT h u0 u1
    omega
  · obtain ⟨x0,x1,y0,y1,hz⟩ := h1
    have bz := f.rangeT h x0 x1
    obtain ⟨u0,u1,v0,v1,hr⟩ := h2
    have br := f.rangeS h v0 v1
    have ar := f.onedim h hs v0 v1
    omega
  · obtain ⟨x0,x1,y0,y1,hz⟩ := h1
    have bz := f.rangeT h x0 x1
    obtain ⟨u0,u1,v0,v1,hr⟩ := h2
    have br := f.rangeT h u0 u1
    have bb := f.pairT h x0 x1 u0 u1
    omega


end DoubleEven.Frame
