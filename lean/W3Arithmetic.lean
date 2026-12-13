import DEResult

/- Width three uses the original cyclic coordinates n = 3h, a = 3t.
   No modular inverse of the long step is introduced. -/
namespace DoubleEven

structure W3Data (n a : ℤ) : Prop where
  no : n%2=1
  ae : a%2=0
  low : 24 ≤ a
  high : 2*a+15 ≤ n
  dn : 3 ∣ n
  da : 3 ∣ a
  bez : ∃ u v : ℤ, u*n+v*a=3
  away : ∀ q : ℤ, n ≠ q*a+3 ∧ n ≠ q*a-3

theorem w3_data {h t : ℕ} (ho : h%2=1) (te : t%2=0) (lo : 8 ≤ t) (ha : 2*t+5 ≤ h)
    (cop : Nat.gcd h t=1) (hm : ¬t ∣ h-1) (hp : ¬t ∣ h+1) :
    W3Data (↑(3*h:ℕ)) (↑(3*t:ℕ)) := by
  rw [Int.natCast_mul,Int.natCast_mul,show ((3:ℕ):ℤ)=3 by rfl]
  refine ⟨by omega,by omega,by omega,by omega,⟨h,rfl⟩,⟨t,rfl⟩,?_,?_⟩
  · have e := Nat.gcd_eq_gcd_ab h t
    rw [cop,Int.natCast_one] at e
    exact ⟨Nat.gcdA h t,Nat.gcdB h t,by grind only⟩
  · intro q
    have e : q*(3*(t:ℤ))=3*((t:ℤ)*q) := by grind only
    constructor
    · intro he
      apply hm
      apply Int.natCast_dvd_natCast.mp
      rw [Int.natCast_sub (by omega : 1 ≤ h), Int.natCast_one]
      exact ⟨q,by omega⟩
    · intro he
      apply hp
      apply Int.natCast_dvd_natCast.mp
      rw [Int.natCast_add,Int.natCast_one]
      exact ⟨q,by omega⟩

variable {n a : ℤ}

theorem W3Data.npos (h : W3Data n a) : 63 ≤ n := by
  have := h.low;have := h.high;omega

theorem W3Data.shape (h : W3Data n a) : ∃ H L w e, Shape n a H L w e := by
  have ha:=h.low;have := h.high;have := h.ae;have := h.no
  let q := n/(2*a)
  have hq : 1 ≤ q := (Int.le_ediv_iff_mul_le (by omega : 0<2*a)).mpr (by omega)
  have hl : q*(2*a) ≤ n :=
    (Int.le_ediv_iff_mul_le (by omega : 0<2*a)).mp (Int.le_refl q)
  have hu : n < (q+1)*(2*a) :=
    (Int.ediv_lt_iff_lt_mul (by omega : 0<2*a)).mp (show q<q+1 by omega)
  have he : q*(2*a)=2*(q*a) := by grind only
  rw [Int.add_mul,Int.one_mul] at hu
  let l := n-(2*q+1)*a
  have el : l=n-q*(2*a)-a := by unfold l; grind only
  have odd : l%2=1 := by omega
  by_cases h1 : 0<l
  · refine ⟨2*q,l-1,a-l,1,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> omega
  · refine ⟨2*q,-l-1,a+l,-1,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> omega


/-- Both l and w are odd multiples of 3. The two excluded residues
rule out w = 3, leaving only the two ordinary height profiles. -/
theorem W3Data.width (h : W3Data n a) {H L w e : ℤ} (s : Shape n a H L w e) :
    2 ≤ L ∧ 9 ≤ w := by
  have eq := s.size
  have eq' := s.xsize
  have hl : 3 ∣ L+1 := by
    have m : 3 ∣ n-(H+1)*a := dvd_sub h.dn (dvd_mul_of_dvd_right h.da _)
    rw [eq,add_sub_cancel_left] at m
    rcases s.sign with he|he
    · rw [he,neg_one_mul,dvd_neg] at m;exact m
    · rw [he,one_mul] at m;exact m
  have hw : 3 ∣ w := by
    have aux := dvd_sub h.da hl
    rw [show a-(L+1)=w by have:=s.dim;omega] at aux
    exact aux
  have ne : w≠3 := by
    intro he
    have near := h.away (H+1+e)
    rw [he] at eq'
    have := s.sign
    omega
  have := s.wO;have := s.l0;have := s.w1
  omega

theorem W3Data.chart (h : W3Data n a) : ∃ f, Chart n a f := by
  obtain ⟨H,L,w,e,s⟩ := h.shape
  obtain ⟨hl,hw⟩ := h.width s
  have := s.h2;have := s.hE;have := s.sign;have := s.lE
  have hw5 : 5 ≤ w := by omega
  by_cases h1 : 4 ≤ H+1+e ∨ (H=2 ∧ e = -1 ∧ L ≤ 2*w-4)
  · exact ⟨first L H w e,first_ok L H w e hl s.h2 hw5 s.sign h1,s.lE,s.hE,s.wO,
      s.dim,s.size,Or.inl hw5⟩
  have hh : H=2 := by omega
  have he : e= -1 := by omega
  have hr : 2*(w-1) ≤ L := by omega
  subst H e
  exact ⟨second L w,second_ok L w (by omega) hr s.lE s.wO,s.lE,s.hE,s.wO,
    s.dim,s.size,Or.inl hw5⟩

theorem W3Data.full_height (h : W3Data n a) : ∃ f J, Chart n a f ∧ f.Height J := by
  obtain ⟨f,hf⟩ := h.chart
  obtain ⟨J,hj⟩ := f.height hf.valid hf.evenL hf.oddW hf.evenH
  exact ⟨f,J,hf,hj⟩

/-- Length-five injectivity for the ambient square grid. -/
theorem W3Data.no_rel (h : W3Data n a) {x y q : ℤ}
    (rel : x+y*a=q*n) (short : ab x+ab y ≤ 5) : x=0 ∧ y=0 := by
  have hn:=h.npos;have ha:=h.low;have hi:=h.high
  unfold ab at short
  have hx : 3 ∣ x := by
    have := dvd_sub (dvd_mul_of_dvd_right h.dn q) (dvd_mul_of_dvd_right h.da y)
    rw [show q*n-y*a=x by omega] at this
    exact this
  have x0 : x=0 := by
    by_cases zero : x=0
    · exact zero
    have lo := Int.mul_le_mul_of_nonneg_right (show -2 ≤ y by omega) (show 0 ≤ a by omega)
    have up := Int.mul_le_mul_of_nonneg_right (show y ≤ 2 by omega) (show 0 ≤ a by omega)
    have e := tiny (by omega) (by omega) rel
    rcases Int.lt_trichotomy y 0 with hy|hy|hy
    · have := Int.mul_le_mul_of_nonneg_right (show y ≤ -1 by omega) (show 0 ≤ a by omega)
      omega
    · rw [hy,Int.zero_mul] at e;omega
    · have := Int.mul_le_mul_of_nonneg_right (show 1 ≤ y by omega) (show 0 ≤ a by omega)
      omega
  obtain ⟨u,v,bez⟩ := h.bez
  have e : 3*y=(y*u+v*q)*n := by
    rw [←bez,add_mul,add_mul,show v*q*n=v*(y*a) by grind only]
    grind only
  have := tiny (by omega) (by omega) e
  omega

namespace Frame
variable (f : Frame)

theorem w3_unequal_l (h : W3Data n a) (c : Chart n a f) : f.a≠2*f.l := by
  intro he
  have ha := c.dim
  rw [he] at ha
  have := h.low
  have hn := c.size
  rw [ha] at hn
  obtain ⟨u,v,bez⟩ := h.bez
  have eq : 3=(u*(2*f.C+f.e)+v*2)*f.l := by
    rw [←bez,hn,ha]
    grind only
  have := tiny (by omega) (by omega) eq
  omega

theorem w3_sep (h : W3Data n a) (c : Chart n a f)
    {x y u v : ℤ} (eq : f.rep n u v=f.rep n x y)
    (dist : ab (u-x)+ab (v-y) ≤ 5 ∨ f.w=1 ∧ ab (u-x)+ab (v-y) ≤ 7) :
    u=x ∧ v=y := by
  obtain ⟨q,hq⟩ := f.rep_mod.mp eq
  rw [← c.dim] at hq
  have s : ab (-(f.e*(v-y))) = ab (v-y) := by
    rcases c.valid.1.sign with he|he <;> rw [he] <;> unfold ab <;> omega
  have hw := h.width c.shape
  have hh := h.no_rel hq (by rw [s];omega)
  rcases c.valid.1.sign with he|he <;> rw [he] at hh <;> omega

end Frame
end DoubleEven
