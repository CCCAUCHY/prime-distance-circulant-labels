import DEHeight
namespace DoubleEven

structure Hyp (n a b : Int) : Prop where
  no : n%2=1
  ae : a%2=0
  be : b%2=0
  low : 8 ≤ a
  order : a ≤ b
  high : 2*b+5 ≤ n
  inv : ∃ (q : Int), a*b=q*n+1 ∨ a*b=q*n-1

variable {n a b : Int}

theorem tiny {p x y : Int} (hp : 0 < p) (lt : -p < x ∧ x < p) (eq : x=y*p) :
    x=0 := by
  rcases Int.lt_trichotomy y 0 with h|h|h
  · have hl := Int.mul_le_mul_of_nonneg_right (show y ≤ -1 by omega) (show 0 ≤ p by omega)
    rw [Int.neg_mul,Int.one_mul] at hl
    omega
  · rw [h,Int.zero_mul] at eq;omega
  · have hl := Int.mul_le_mul_of_nonneg_right (show 1 ≤ y by omega) (show 0 ≤ p by omega)
    rw [Int.one_mul] at hl
    omega

theorem tiny_even {p x y : Int} (hp : 0 < p) (ho : p%2=1) (he : x%2=0)
    (lt : -2*p < x ∧ x < 2*p) (eq : x=y*p) : x=0 := by
  by_cases h : y ≤ -2
  · have hl := Int.mul_le_mul_of_nonneg_right h (show 0 ≤ p by omega)
    rw [Int.neg_mul] at hl
    omega
  by_cases ht : 2 ≤ y
  · have hl := Int.mul_le_mul_of_nonneg_right ht (show 0 ≤ p by omega)
    omega
  have yy : y= -1 ∨ y=0 ∨ y=1 := by omega
  rcases yy with yy|yy|yy <;> rw [yy] at eq <;> omega

theorem Hyp.npos (h : Hyp n a b) : 21 ≤ n := by
  have := h.low;have := h.order;have := h.high;omega

theorem Hyp.reciprocal (h : Hyp n a b) {x y d : Int} (eq : x*a=y*n+d) :
    ∃ r, x-d*b=r*n ∨ x+d*b=r*n := by
  obtain ⟨q,e|e⟩ := h.inv
  · refine ⟨y*b-x*q,Or.inl ?_⟩
    grind only
  · refine ⟨x*q-y*b,Or.inr ?_⟩
    grind only

theorem Hyp.unique (h : Hyp n a b) {x y : Int} (lo : 0 < x) (hi : 2*x < n)
    (eq : x*a=y*n+1 ∨ x*a=y*n-1) : x=b := by
  have := h.low;have := h.order;have := h.high
  have aux : ∃ r, x-b=r*n ∨ x+b=r*n := by
    rcases eq with e|e
    · simpa using h.reciprocal e
    · obtain ⟨r,h1|h1⟩ := h.reciprocal (show x*a=y*n+(-1) by omega)
      · exact ⟨r,Or.inr (by omega)⟩
      · exact ⟨r,Or.inl (by omega)⟩
  obtain ⟨r,e|e⟩ := aux
  · have := tiny (by omega) (by omega) e;omega
  · have := tiny (by omega) (by omega) e;omega

structure Shape (n a H L w e : Int) : Prop where
  h2 : 2 ≤ H
  hE : H%2=0
  l0 : 0 ≤ L
  lE : L%2=0
  w1 : 1 ≤ w
  wO : w%2=1
  sign : e = -1 ∨ e=1
  dim : a=L+1+w
  size : n=(H+1)*a+e*(L+1)

theorem Hyp.shape (h : Hyp n a b) : ∃ H L w e, Shape n a H L w e := by
  have ha:=h.low;have := h.order;have := h.high;have := h.ae;have := h.no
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
  · refine ⟨2*q,l-1,a-l,1,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> (try omega)
  · refine ⟨2*q,-l-1,a+l,-1,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> (try omega)

variable {H L w e : Int}

theorem Shape.xsize (s : Shape n a H L w e) : n=(H+1+e)*a-e*w := by
  have := s.dim
  have := s.size
  grind only

theorem Shape.high (s : Shape n a H L w e) (h : Hyp n a b) :
    H*a<n ∧ 8*H<n ∧ 2*(H+2)<n := by
  have := s.dim;have := s.w1;have := s.l0;have := s.h2
  have m := Int.mul_le_mul_of_nonneg_left h.low (show 0 ≤ H by omega)
  rw [Int.mul_comm H 8] at m
  have eq := s.size
  rw [Int.add_mul,Int.one_mul] at eq
  rcases s.sign with ee|ee <;> rw [ee] at eq <;> omega

theorem Shape.nontrivial (s : Shape n a H L w e) (h : Hyp n a b) : 2 ≤ L := by
  have := s.lE;have := s.l0;have := s.h2
  by_cases hL : L=0
  · have hh := s.high h
    have eq := s.size
    rw [hL] at eq
    have := s.sign
    have : H+1=b := h.unique (y:=1) (by omega) (by omega) (by omega)
    have := h.be;have := s.hE;omega
  omega

theorem Shape.unit (s : Shape n a H L w e) (h : Hyp n a b) (hw : w=1) :
    H+1+e=b ∧ n=a*b-e := by
  have hh := s.high h
  have := s.h2;have := s.sign
  have eq := s.xsize
  rw [hw] at eq
  have hb : H+1+e=b := h.unique (y:=1) (by omega) (by omega) (by omega)
  rw [hb,Int.mul_comm b a] at eq
  exact ⟨hb,by omega⟩

theorem Shape.not_three (s : Shape n a H L w e) (h : Hyp n a b) : w≠3 := by
  intro hw
  have hh := s.high h
  have h1:=s.h2;have h2:=s.sign
  have h3:=h.low;have h4:=h.order;have h5:=h.high
  have h6:=h.be;have h7:=s.hE
  have eq := s.xsize
  rw [hw] at eq
  have aux : ∃ r, (H+1+e)-3*b=r*n ∨ (H+1+e)+3*b=r*n := by
    rcases h2 with ee|ee
    · obtain ⟨r,hr|hr⟩ := h.reciprocal (x:=H+1+e) (d:=-3) (y:=1) (by omega)
      · exact ⟨r,Or.inr (by omega)⟩
      · exact ⟨r,Or.inl (by omega)⟩
    · exact h.reciprocal (y:=1) (by omega)
  have hb : H+1+e=3*b := by
    obtain ⟨r,hr|hr⟩ := aux
    · have := tiny_even (by omega) h.no (by omega) (by omega) hr;omega
    · have := tiny_even (by omega) h.no (by omega) (by omega) hr;omega
  rw [hb, Int.mul_assoc,Int.mul_comm b a] at eq
  have mp := Int.mul_le_mul_of_nonneg_right h3 (show 0 ≤ b by omega)
  obtain ⟨q,hq|hq⟩ := h.inv
  · have := tiny (by omega) (by omega) (show a*b-1=q*n by omega);omega
  · have := tiny (by omega) (by omega) (show a*b+1=q*n by omega);omega

theorem Shape.hard_seven (s : Shape n a H L w e) (h : Hyp n a b)
    (hw : 5 ≤ w) (hh : H=2) (he : e= -1) (hl : 2*(w-1) ≤ L) : 7 ≤ w := by
  have := s.wO
  by_cases h7 : 7 ≤ w
  · exact h7
  have hw5 : w=5 := by omega
  have eq := s.xsize
  rw [hh,he,hw5] at eq
  have := s.dim;have := h.order;have := h.high
  obtain ⟨r,hr|hr⟩ := h.reciprocal (x:=2) (y:=1) (d:= -5) (by omega)
  · have eq' : 5*(n-2*b)-4=(5-2*r)*n := by grind only
    have := tiny (by omega) (by omega) eq';omega
  · have eq' : 5*(n-2*b)+4=(5+2*r)*n := by grind only
    have := tiny (by omega) (by omega) eq';omega

structure Chart (n a : Int) (f : Frame) : Prop where
  valid : f.Valid
  evenL : f.L%2=0
  evenH : f.H%2=0
  oddW : f.w%2=1
  dim : a=f.a
  size : n=f.C*a+f.e*f.l
  spec : (5 ≤ f.w) ∨
    (f.w=1 ∧ ((f.e=1 ∧ 6 ≤ f.H ∧ 6 ≤ f.L ∧ f=third f.L f.H) ∨
               (f.e= -1 ∧ 8 ≤ f.H ∧ 6 ≤ f.L ∧ f=fourth f.L f.H)))

theorem Hyp.chart (h : Hyp n a b) : ∃ f, Chart n a f := by
  obtain ⟨H,L,w,e,s⟩ := h.shape
  have hl := s.nontrivial h
  have hw := s.not_three h
  have := s.wO;have := s.w1;have := s.h2;have := s.hE;have := s.sign
  by_cases hw1 : w=1
  · have := s.unit h hw1
    have := h.low;have := h.order;have := s.dim
    subst w
    rcases s.sign with rfl|rfl
    · exact ⟨fourth L H,fourth_ok L H (by omega) (by omega),s.lE,s.hE,s.wO,s.dim,
        s.size,Or.inr ⟨rfl,Or.inr ⟨rfl,by change 8 ≤ H;omega,by change 6 ≤ L;omega,rfl⟩⟩⟩
    · exact ⟨third L H,third_ok L H (by omega) (by omega),s.lE,s.hE,s.wO,s.dim,
        s.size,Or.inr ⟨rfl,Or.inl ⟨rfl,by change 6 ≤ H;omega,by change 6 ≤ L;omega,rfl⟩⟩⟩
  have hw5 : 5 ≤ w := by omega
  by_cases h1 : 4 ≤ H+1+e ∨ (H=2 ∧ e = -1 ∧ L ≤ 2*w-4)
  · exact ⟨first L H w e,first_ok L H w e hl s.h2 hw5 s.sign h1,s.lE,s.hE,s.wO,
      s.dim,s.size,Or.inl hw5⟩
  have := s.lE
  have hh : H=2 := by omega
  have he : e= -1 := by omega
  have hr : 2*(w-1) ≤ L := by omega
  have hw7 := s.hard_seven h hw5 hh he hr
  subst H e
  exact ⟨second L w,second_ok L w hw7 hr s.lE s.wO,s.lE,s.hE,s.wO,
    s.dim,s.size,Or.inl hw5⟩

theorem Hyp.full_height (h : Hyp n a b) : ∃ f J, Chart n a f ∧ f.Height J := by
  obtain ⟨f,hf⟩ := h.chart
  obtain ⟨J,hj⟩ := f.height hf.valid hf.evenL hf.oddW hf.evenH
  exact ⟨f,J,hf,hj⟩

end DoubleEven
