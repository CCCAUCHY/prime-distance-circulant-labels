import DEStair
namespace DoubleEven

private theorem least_integer (R : Int → Prop) (l z : Int)
    (lower : ∀ u, R u → l ≤ u) (hz : R z) : ∃ u, R u ∧ ∀ v, R v → u ≤ v := by
  have aux : ∀ m : Nat, ∀ z, R z → z-l ≤ m → ∃ u, R u ∧ ∀ v, R v → u ≤ v := by
    intro m
    induction m with
    | zero =>
      intro i hi hi'
      exact ⟨i,hi,fun j hj => by have := lower j hj; omega⟩
    | succ m ih =>
      intro i hi hi'
      by_cases hh : ∃ j, R j ∧ j < i
      · obtain ⟨j,hj,lt⟩ := hh
        exact ih j hj (by omega)
      · refine ⟨i,hi,?_⟩
        intro j hj
        by_cases h : i ≤ j
        · exact h
        · exact False.elim (hh ⟨j,hj,by omega⟩)
  exact aux (z-l).toNat z hz (by omega)

theorem ab_triangle (x y z : Int) : ab (z-x) ≤ ab (y-x)+ab (z-y) := by
  unfold ab;omega

def adjust (x y z : Int) := z-(z-x-y)%2

theorem adjust_step {x y u v z r : Int} (edge : ab (u-x)+ab (v-y)=1)
    (near : ab (r-z) ≤ 1) :
    ab (adjust u v r-adjust x y z)=1 := by
  unfold ab at *
  unfold adjust
  omega

theorem adjust_lock {x y u v z r : Int} (edge : ab (u-x)+ab (v-y)=1)
    (far : ab (r-z)=1) :
    adjust u v r-adjust x y z=r-z := by
  unfold ab at *
  unfold adjust
  omega

namespace Frame
variable (f : Frame)

def Pre (x y z : Int) : Prop := ∃ i j d k p : Int, f.Band i j d ∧
    x=i+(k*f.a-p*f.l) ∧ y=j+(k*f.e+p*f.C) ∧ z=d+(k*f.A+p*f.B)

theorem pre_base {i j d : Int} (h : f.Band i j d) : f.Pre i j d :=
  ⟨i,j,d,0,0,h,by simp,by simp,by simp⟩

theorem origin (h : f.Common) : f.Pre 0 0 0 := by
  have := h.h2
  apply f.pre_base
  left
  unfold U
  rw [h.s0]
  omega

theorem shift {i j d : Int} (h : f.Pre i j d) (k p : Int) :
    f.Pre (i+(k*f.a-p*f.l)) (j+(k*f.e+p*f.C)) (d+(k*f.A+p*f.B)) := by
  obtain ⟨x,y,z,r,q,b,h1,h2,h3⟩ := h
  exact ⟨x,y,z,r+k,q+p,b,by grind only,by grind only,by grind only⟩

theorem pre_lip (hv : f.Valid) (hl : f.L%2=0) (hw : f.w%2=1)
    {x y z u v r : Int} (h1 : f.Pre x y z) (h2 : f.Pre u v r) :
    ab (r-z) ≤ ab (u-x)+ab (v-y) := by
  obtain ⟨i,j,d,k,p,b,hx,hy,hz⟩ := h1
  obtain ⟨i',j',d',k',p',b',hu,hv',hr⟩ := h2
  have := f.all hv hl hw (k'-k) (p'-p) i j d i' j' d' b b'
  rw [show r-z=d'+((k'-k)*f.A+(p'-p)*f.B)-d by grind only,
      show u-x=i'+((k'-k)*f.a-(p'-p)*f.l)-i by grind only,
      show v-y=j'+((k'-k)*f.e+(p'-p)*f.C)-j by grind only]
  exact this

def MinAt (x y z : Int) : Prop :=
  (∃ i j d, f.Pre i j d ∧ z=d+ab (x-i)+ab (y-j)) ∧
  ∀ i j d, f.Pre i j d → z ≤ d+ab (x-i)+ab (y-j)

theorem min_exists (hv : f.Valid) (hl : f.L%2=0) (hw : f.w%2=1) (x y : Int) :
    ∃ z, f.MinAt x y z := by
  have o := f.origin hv.1
  let R := fun z => ∃ i j d, f.Pre i j d ∧ z=d+ab (x-i)+ab (y-j)
  have lower : ∀ z, R z → -ab x-ab y ≤ z := by
    intro z hr
    obtain ⟨i,j,d,b,h⟩ := hr
    have := f.pre_lip hv hl hw b o
    have a := ab_triangle i x 0
    have c := ab_triangle j y 0
    have e := (ab_ge (0-d)).1
    rw [Int.zero_sub x,ab_sym] at a
    rw [Int.zero_sub y,ab_sym] at c
    omega
  obtain ⟨z,hz,m⟩ := least_integer R _ (0+ab (x-0)+ab (y-0)) lower ⟨0,0,0,o,rfl⟩
  exact ⟨z,hz,fun i j d b => m _ ⟨i,j,d,b,rfl⟩⟩

theorem min_le {x y z u v r : Int} (h1 : f.MinAt x y z) (h2 : f.MinAt u v r) :
    r ≤ z+ab (u-x)+ab (v-y) := by
  obtain ⟨i,j,d,b,h⟩ := h1.1
  have a := h2.2 i j d b
  have := ab_triangle i x u
  have := ab_triangle j y v
  omega

theorem min_exact (hv : f.Valid) (hl : f.L%2=0) (hw : f.w%2=1)
    {x y z r : Int} (m : f.MinAt x y z) (b : f.Pre x y r) : z=r := by
  have h := m.2 x y r b
  rw [Int.sub_self,Int.sub_self,show ab 0=0 by rfl] at h
  obtain ⟨i,j,d,c,e⟩ := m.1
  have := f.pre_lip hv hl hw c b
  have := ab_ge (r-d)
  omega

theorem min_move {x y z u v r : Int} (m : f.MinAt x y z) (n : f.MinAt u v r)
    (k p : Int) (he : u=x+(k*f.a-p*f.l)) (hf : v=y+(k*f.e+p*f.C)) :
    r=z+(k*f.A+p*f.B) := by
  obtain ⟨i,j,d,b,e⟩ := m.1
  obtain ⟨i',j',d',b',e'⟩ := n.1
  have h := n.2 _ _ _ (f.shift b k p)
  have g := m.2 _ _ _ (f.shift b' (-k) (-p))
  rw [show u-(i+(k*f.a-p*f.l))=x-i by omega,
      show v-(j+(k*f.e+p*f.C))=y-j by omega] at h
  rw [show x-(i'+(-k*f.a- -p*f.l))=u-i' by grind only,
      show y-(j'+(-k*f.e+ -p*f.C))=v-j' by grind only,
      show -k*f.A+ -p*f.B= -(k*f.A+p*f.B) by grind only] at g
  omega

structure Height (J : Int → Int → Int) : Prop where
  lock : ∀ x y z, f.Band x y z → J x y = adjust x y z
  edge : ∀ x y u v, ab (u-x)+ab (v-y)=1 → ab (J u v-J x y)=1
  move : ∀ x y k p, J (x+(k*f.a-p*f.l)) (y+(k*f.e+p*f.C)) = J x y+(k*f.A+p*f.B)

theorem height (hv : f.Valid) (hl : f.L%2=0) (hw : f.w%2=1) (hh : f.H%2=0) :
    ∃ J, f.Height J := by
  let F := fun x y => Classical.choose (f.min_exists hv hl hw x y)
  have hm : ∀ x y, f.MinAt x y (F x y) :=
    fun x y => Classical.choose_spec (f.min_exists hv hl hw x y)
  refine ⟨fun x y => adjust x y (F x y),?_,?_,?_⟩
  · intro x y z b
    rw [f.min_exact hv hl hw (hm x y) (f.pre_base b)]
  · intro x y u v e
    apply adjust_step e
    have hu := f.min_le (hm x y) (hm u v)
    have hx := f.min_le (hm u v) (hm x y)
    unfold ab at *
    omega
  · intro x y k p
    rw [f.min_move (hm x y) (hm _ _) k p rfl rfl]
    have ha := hv.1.amod
    have hb := hv.1.bmod
    have he := hv.1.sign
    have h1 : f.A-f.a-f.e = 2*((f.A-f.a-f.e)/2) := by unfold a;omega
    have h2 : f.B+f.l-f.C = 2*((f.B+f.l-f.C)/2) := by unfold l C;omega
    have aux : k*f.A+p*f.B-(k*f.a-p*f.l)-(k*f.e+p*f.C) =
        2*(k*((f.A-f.a-f.e)/2)+p*((f.B+f.l-f.C)/2)) := by
      rw [show k*f.A+p*f.B-(k*f.a-p*f.l)-(k*f.e+p*f.C)=
        k*(f.A-f.a-f.e)+p*(f.B+f.l-f.C) by grind only]
      exact (show k*(f.A-f.a-f.e)+p*(f.B+f.l-f.C) =
        k*(2*((f.A-f.a-f.e)/2))+p*(2*((f.B+f.l-f.C)/2))
        from by congr 1; exact congrArg (k * ·) h1; exact congrArg (p * ·) h2).trans (by grind only)
    unfold adjust
    omega

end Frame
end DoubleEven
