import DEPlane
namespace DoubleEven

private theorem increasing {g : Int → Int} (step : ∀ i, g i < g (i+1))
    {i j : Int} (h : i ≤ j) : g i + (j-i) ≤ g j := by
  have aux : ∀ n : Nat, g i+(n:Int) ≤ g (i+n) := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      have := step (i+k)
      rw [show i+((k+1:Nat):Int)=i+(k:Int)+1 by omega];omega
  have := aux (j-i).toNat
  rw [Int.toNat_of_nonneg (by omega),show i+(j-i)=j by omega] at this
  exact this

private theorem brackets (g : Int → Int) (step : ∀ i, g i < g (i+1)) (x : Int) :
    ∃ i, g i ≤ x ∧ x < g (i+1) := by
  let l := x-g 0
  have aux : ∀ n : Nat, ∀ u v : Int, v-u ≤ n → g u ≤ x → x < g v →
      ∃ i, g i ≤ x ∧ x < g (i+1) := by
    intro n
    induction n with
    | zero =>
      intro u v h hu hv
      have := increasing step (show v ≤ u by omega)
      omega
    | succ n ih =>
      intro u v h hu hv
      by_cases b : x < g (u+1)
      · exact ⟨u,hu,b⟩
      · exact ih (u+1) v (by omega) (by omega) hv
  have lo := increasing step (show -(ab l) ≤ 0 by unfold ab;omega)
  have hi := increasing step (show 0 ≤ ab l +1 by unfold ab;omega)
  exact aux (2*l.natAbs+1) (-ab l) (ab l+1) (by unfold ab;omega)
    (by have := ab_ge l;unfold l at *;omega) (by have := ab_ge l;unfold l at *;omega)

namespace Frame
variable (f : Frame)

def wall (y : Int) : Int := -(y/f.C)*f.l
def gate (y k : Int) : Int := k*f.a + f.wall (y-k*f.e)

theorem wall_move (h : f.Common) (y p : Int) :
    f.wall (y+p*f.C)=f.wall y-p*f.l := by
  have := h.h2
  unfold wall
  rw [Int.add_mul_ediv_right _ _ (by unfold C;omega)]
  grind only

theorem wall_zero {j : Int} (lo : 0 ≤ j) (hi : j ≤ f.H) : f.wall j=0 := by
  unfold wall
  rw [Int.ediv_eq_zero_of_lt lo (by unfold C;omega)];simp

theorem wall_step (h : f.Common) (y : Int) :
    f.wall (y+1)=f.wall y ∨ f.wall (y+1)=f.wall y-f.l ∧
      ∃ p, y= -1+p*f.C ∧ f.wall (y+1)= -p*f.l := by
  obtain ⟨j,p,lo,hi,rfl⟩ := f.row_split h y
  rw [f.wall_move h, f.wall_zero lo hi]
  by_cases jh : j=f.H
  · have z : f.wall 0=0 := f.wall_zero (by omega) (by omega)
    rw [show j+p*f.C+1=0+(p+1)*f.C by rw [Int.add_mul,Int.one_mul];unfold C;omega,
        f.wall_move h,z]
    right
    refine ⟨by grind only,p+1,?_,by grind only⟩
    rw [Int.add_mul,Int.one_mul];unfold C;omega
  · rw [show j+p*f.C+1=j+1+p*f.C by omega,f.wall_move h,f.wall_zero (by omega) (by omega)]
    exact Or.inl rfl

theorem wall_drift (h : f.Common) (y : Int) :
    f.wall y-f.l ≤ f.wall (y-f.e) ∧ f.wall (y-f.e) ≤ f.wall y+f.l := by
  have hl := h.l2
  have h1 := (f.wall_step h y).imp_right And.left
  have h2 := (f.wall_step h (y-1)).imp_right And.left
  rw [show y-1+1=y by omega] at h2
  unfold l at *
  rcases h.sign with e|e
  · rw [show y-f.e=y+1 by omega];omega
  · rw [show y-f.e=y-1 by omega];omega

theorem gate_step (h : f.Common) (y k : Int) : f.gate y k < f.gate y (k+1) := by
  have := f.wall_drift h (y-k*f.e)
  have := h.w1
  unfold gate
  rw [show y-(k+1)*f.e=y-k*f.e-f.e by grind only,Int.add_mul,Int.one_mul]
  unfold a
  unfold l at *
  omega

def Level (x y k : Int) := f.gate y k ≤ x ∧ x < f.gate y (k+1)

theorem level_exists (h : f.Common) (x y : Int) : ∃ k, f.Level x y k :=
  brackets _ (f.gate_step h y) x

theorem level_unique (h : f.Common) {x y k p : Int} (a : f.Level x y k)
    (b : f.Level x y p) : k=p := by
  unfold Level at *
  rcases Int.lt_trichotomy k p with lt|eq|gt
  · have := increasing (f.gate_step h y) (show k+1 ≤ p by omega);omega
  · exact eq
  · have := increasing (f.gate_step h y) (show p+1 ≤ k by omega);omega

noncomputable def level (h : f.Common) (x y : Int) :=
  Classical.choose (f.level_exists h x y)
theorem is_level (h : f.Common) (x y : Int) : f.Level x y (f.level h x y) :=
  Classical.choose_spec (f.level_exists h x y)

noncomputable def tone (h : f.Common) (x y : Int) : Int := (x+y-f.level h x y)%2
theorem tone_at (h : f.Common) {x y k : Int} (a : f.Level x y k) :
    f.tone h x y = (x+y-k)%2 := by
  unfold tone
  rw [f.level_unique h (f.is_level h x y) a]

theorem gate_move (h : f.Common) (y k p j : Int) :
    f.gate (y+f.PY k p) (j+k) = f.gate y j + f.PX k p := by
  unfold gate PX PY
  rw [show y+(k*f.e+p*f.C)-(j+k)*f.e=y-j*f.e+p*f.C by grind only, f.wall_move h]
  grind only

theorem level_move (h : f.Common) (x y k p : Int) :
    f.level h (x+f.PX k p) (y+f.PY k p)=f.level h x y+k := by
  have hi := f.is_level h x y
  apply f.level_unique h (f.is_level h _ _)
  unfold Level at *
  rw [show f.level h x y+k+1=f.level h x y+1+k by omega, f.gate_move h,f.gate_move h]
  omega

theorem tone_eq {n a : Int} (c : Chart n a f) {x y u v : Int}
    (eq : f.rep n x y=f.rep n u v) : f.tone c.valid.1 x y=f.tone c.valid.1 u v := by
  obtain ⟨k,p,rfl,rfl⟩ := (f.period c).mp eq
  unfold tone
  rw [f.level_move c.valid.1]
  have he:=c.valid.1.sign
  have := c.evenL;have := c.evenH;have := c.oddW
  have ee : f.a+f.e-1=2*((f.a+f.e-1)/2) := by unfold Frame.a;omega
  have el : f.C-f.l=2*((f.C-f.l)/2) := by unfold C l;omega
  have hd : f.PX k p+f.PY k p-k=2*(k*((f.a+f.e-1)/2)+p*((f.C-f.l)/2)) := by
    unfold PX PY
    rw [show k*f.a-p*f.l+(k*f.e+p*f.C)-k=k*(f.a+f.e-1)+p*(f.C-f.l) by grind only]
    have aa:=congrArg (k * ·) ee
    have bb:=congrArg (p * ·) el
    rw [aa,bb]
    grind only
  omega

theorem tone_U (h : f.Common) {j : Int} (lo : 0 ≤ j) (hi : j ≤ f.H) :
    f.tone h (-1) j=f.tone h 0 j := by
  have h0 : f.gate j 0=0 := by simp [gate,f.wall_zero lo hi]
  have hg := f.gate_step h j 0
  have hn := f.gate_step h j (-1)
  rw [show (-1:Int)+1=0 by rfl] at hn
  have h1 : f.Level (-1) j (-1) := by unfold Level;rw [show (-1:Int)+1=0 by rfl];omega
  have h2 : f.Level 0 j 0 := by unfold Level;omega
  rw [f.tone_at h h1,f.tone_at h h2]
  omega

theorem tone_V (h : f.Common) {i : Int} (lo : 0 ≤ i) (hi : i ≤ f.L) :
    f.tone h i (-1)=f.tone h i 0 := by
  have := h.h2;have := h.l2;have := h.w1
  have hw : f.wall (-1)=f.l := by
    have ht := f.wall_move h (-1) 1
    rw [Int.one_mul,show -1+f.C=f.H by unfold C;omega,
        f.wall_zero (by omega) (by omega),Int.one_mul] at ht
    omega
  have hw2 : f.wall (-2)=f.l := by
    have ht := f.wall_move h (-2) 1
    rw [Int.one_mul,show -2+f.C=f.H-1 by unfold C;omega,
        f.wall_zero (by omega) (by omega),Int.one_mul] at ht
    omega
  have hz := f.wall_zero (j:=0) (by omega) (by omega)
  have h1 := f.wall_zero (j:=1) (by omega) (by omega)
  have val : f.gate (-1) (-1)≤i ∧ i<f.gate 0 1 := by
    unfold gate
    rcases h.sign with e|e
    · simp only [e,show (-1:Int)- -1 * -1= -2 by decide,
        show (0:Int)-1 * -1=1 by decide,hw2,h1]
      unfold l a;omega
    · simp only [e,show (-1:Int)- -1 * 1= 0 by decide,
        show (0:Int)-1 * 1= -1 by decide,hz,hw]
      unfold l a;omega
  have h0 : f.gate 0 0=0 := by simp [gate,hz]
  have hneg : f.gate (-1) 0=f.l := by simp [gate,hw]
  have ht : f.Level i (-1) (-1) := by
    unfold Level
    rw [show (-1:Int)+1=0 by rfl,hneg]
    unfold l;omega
  have ht' : f.Level i 0 0 := by unfold Level;rw [Int.zero_add];omega
  rw [f.tone_at h ht,f.tone_at h ht']
  omega

theorem sameX {n a : Int} (c : Chart n a f) {x y : Int}
    (eq : f.tone c.valid.1 x y = f.tone c.valid.1 (x+1) y) :
    ∃ j, 0 ≤ j ∧ j ≤ f.H ∧ f.rep n x y=f.rep n (-1) j ∧
      f.rep n (x+1) y=f.rep n 0 j := by
  let h := c.valid.1
  let k := f.level h x y
  have hi : f.Level x y k := f.is_level h x y
  have gate : x+1=f.gate y (k+1) := by
    by_cases hp : x+1<f.gate y (k+1)
    · have hj : f.Level (x+1) y k := ⟨by have := hi.1;omega,hp⟩
      rw [f.tone_at h hi,f.tone_at h hj] at eq
      omega
    · have := hi.2;omega
  obtain ⟨j,p,lo,up,hy⟩ := f.row_split h (y-(k+1)*f.e)
  unfold Frame.gate at gate
  rw [hy, f.wall_move h,f.wall_zero lo up] at gate
  refine ⟨j,lo,up,(f.period c).mpr ⟨k+1,p,?_,?_⟩,(f.period c).mpr ⟨k+1,p,?_,?_⟩⟩ <;>
    dsimp only [PX,PY] <;> omega

theorem sameY {n a : Int} (c : Chart n a f) {x y : Int}
    (eq : f.tone c.valid.1 x y = f.tone c.valid.1 x (y+1)) :
    ∃ i, 0 ≤ i ∧ i ≤ f.L ∧ f.rep n x y=f.rep n i (-1) ∧
      f.rep n x (y+1)=f.rep n i 0 := by
  let h := c.valid.1
  let k := f.level h x y
  have hi : f.Level x y k := f.is_level h x y
  have lo : f.gate (y+1) k ≤ x := by
    have := (f.wall_step h (y-k*f.e)).imp_right And.left
    have := h.l2
    have ht := hi.1
    unfold gate at *
    rw [show y+1-k*f.e=y-k*f.e+1 by omega]
    unfold l at *
    omega
  have hi' : f.gate (y+1) (k+1) ≤ x := by
    by_cases hp : x<f.gate (y+1) (k+1)
    · have hj : f.Level x (y+1) k := ⟨lo,hp⟩
      rw [f.tone_at h hi,f.tone_at h hj] at eq
      omega
    · omega
  have hh := hi.2
  unfold gate at hi' hh
  rw [show y+1-(k+1)*f.e=y-(k+1)*f.e+1 by omega] at hi'
  rcases f.wall_step h (y-(k+1)*f.e) with e|⟨shift,p,hy,hw⟩
  · omega
  · let i := x-((k+1)*f.a-p*f.l)
    rw [Int.neg_mul] at hw
    have hb : 0 ≤ i ∧ i ≤ f.L := by unfold i;unfold l at *;omega
    refine ⟨i,hb.1,hb.2,(f.period c).mpr ⟨k+1,p,?_,?_⟩,(f.period c).mpr ⟨k+1,p,?_,?_⟩⟩ <;>
      dsimp only [PX,PY,i] <;> omega

theorem Height.constant {n a : Int} {J : Int → Int → Int}
    (c : Chart n a f) (hj : f.Height J) {x y u v : Int}
    (eq : f.rep n x y=f.rep n u v) : J x y%3=J u v%3 := by
  obtain ⟨k,p,rfl,rfl⟩ := (f.period c).mp eq
  have := c.valid.1.amod
  have := c.valid.1.bmod
  have ha : k*f.A=3*(k*(f.A/3)) := by
    exact (congrArg (k * ·) (show f.A=3*(f.A/3) by omega)).trans (by grind only)
  have hb : p*f.B=3*(p*(f.B/3)) := by
    exact (congrArg (p * ·) (show f.B=3*(f.B/3) by omega)).trans (by grind only)
  unfold PX PY
  rw [hj.move]
  omega

theorem Height.axis {J : Int → Int → Int} (hj : f.Height J) {j : Int}
    (lo : 0 ≤ j) (hi : j ≤ f.H) : J 0 j - J (-1) j= -1 := by
  rw [hj.lock _ _ _ (Or.inl (show f.U 0 j (-0+f.s j) from
      ⟨by decide,by decide,lo,hi,rfl⟩)),
      hj.lock _ _ _ (Or.inl (show f.U (-1) j (-(-1)+f.s j) from
      ⟨by decide,by decide,lo,hi,rfl⟩))]
  unfold adjust;omega

theorem Height.row {J : Int → Int → Int} (hj : f.Height J) {i : Int}
    (lo : 0 ≤ i) (hi : i ≤ f.L) : J i 0-J i (-1)=1 := by
  rw [hj.lock _ _ _ (Or.inr (show f.V i 0 (f.t i+0) from
      ⟨lo,hi,by decide,by decide,rfl⟩)),
      hj.lock _ _ _ (Or.inr (show f.V i (-1) (f.t i+ -1) from
      ⟨lo,hi,by decide,by decide,rfl⟩))]
  unfold adjust;omega

end Frame
end DoubleEven
