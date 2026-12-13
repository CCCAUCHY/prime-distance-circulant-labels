import DETail
namespace DoubleEven

def Between (x y z : Int) : Prop := x ≤ y ∧ y ≤ z ∨ z ≤ y ∧ y ≤ x

theorem abs_add {x y z : Int} (h : Between x y z) :
    ab (y-x) + ab (z-y) = ab (z-x) := by
  unfold ab
  unfold Between at h
  omega

/-- Every rectangular interval joining the two sides of a staircase meets it. -/
theorem bridge (b : Int → Int) (dec : ∀ y, b (y+1) ≤ b y)
    {x y u v : Int} (left : x ≤ b y) (right : b v ≤ u) :
    ∃ i j, Between x i u ∧ Between y j v ∧ b (j+1) ≤ i ∧ i ≤ b j := by
  have aux : ∀ (n : Nat) (y : Int), ab (y-v) ≤ n → x ≤ b y →
      ∃ i j, Between x i u ∧ Between y j v ∧ b (j+1) ≤ i ∧ i ≤ b j := by
    intro n
    induction n with
    | zero =>
      intro k hk h
      unfold ab at hk
      have : k=v := by omega
      subst k
      exact ⟨b v,v,Or.inl ⟨h,right⟩,Or.inl ⟨by omega,by omega⟩,dec v,by omega⟩
    | succ n ih =>
      intro k hk h
      unfold ab at hk
      by_cases hc : b k ≤ u
      · refine ⟨b k,k,Or.inl ⟨h,hc⟩,?_,dec k,by omega⟩
        unfold Between;omega
      have nk : k ≠ v := by intro e;rw [e] at hc;omega
      by_cases kv : k < v
      · by_cases lt : x ≤ b (k+1)
        · obtain ⟨i,j,aa,bb,cc⟩ := ih (k+1) (by unfold ab;omega) lt
          exact ⟨i,j,aa,by unfold Between at *;omega,cc⟩
        · exact ⟨x,k,by unfold Between;omega,by unfold Between;omega,by omega,h⟩
      · have ht := dec (k-1)
        rw [show k-1+1=k by omega] at ht
        obtain ⟨i,j,aa,bb,cc⟩ := ih (k-1) (by unfold ab;omega) (by omega)
        exact ⟨i,j,aa,by unfold Between at *;omega,cc⟩
  exact aux (y-v).natAbs y (by unfold ab;omega) left

namespace Frame
variable (f : Frame)

def right (y : Int) := (if y%f.C=0 then f.L else 0) - (y/f.C)*f.l

theorem right_period (h : f.Common) (y p : Int) :
    f.right (y+p*f.C)=f.right y-p*f.l := by
  have hH := h.h2
  unfold right
  rw [Int.add_mul_ediv_right _ _ (by unfold C;omega),Int.add_mul_emod_self_right,Int.add_mul]
  omega

theorem right_at (_h : f.Common) {j : Int} (lo : 0 ≤ j) (hi : j ≤ f.H) :
    f.right j = if j=0 then f.L else 0 := by
  unfold right
  have lt : j<f.C := by unfold C;omega
  rw [Int.ediv_eq_zero_of_lt lo lt,Int.emod_eq_of_lt lo lt,Int.zero_mul,Int.sub_zero]

theorem right_end (h : f.Common) : f.right f.C = -1 := by
  have hh := h.h2
  have := f.right_period h 0 1
  rw [Int.one_mul,Int.zero_add,Int.one_mul,f.right_at h (j:=0) (by omega) (by omega),ite_eq_left rfl] at this
  unfold l at this
  omega

theorem right_before (h : f.Common) : f.right (-1) = f.l := by
  have hh := h.h2
  have := f.right_period h (-1) 1
  rw [Int.one_mul,Int.one_mul,show -1+f.C=f.H by unfold C;omega,
      f.right_at h (by omega) (by omega),ite_eq_right (by omega)] at this
  omega

theorem right_before2 (h : f.Common) : f.right (-2) = f.l := by
  have hh := h.h2
  have := f.right_period h (-2) 1
  rw [Int.one_mul,Int.one_mul,show -2+f.C=f.H-1 by unfold C;omega,
      f.right_at h (by omega) (by omega),ite_eq_right (by omega)] at this
  omega

theorem row_split (h : f.Common) (y : Int) :
    ∃ j p : Int, 0 ≤ j ∧ j ≤ f.H ∧ y=j+p*f.C := by
  have hH := h.h2
  have hp : 0 < f.C := by unfold C;omega
  refine ⟨y%f.C,y/f.C,Int.emod_nonneg y (by omega),?_,?_⟩
  · have := Int.emod_lt_of_pos y hp
    unfold C at *
    omega
  · have := Int.ediv_mul_add_emod y f.C
    omega

theorem right_step (h : f.Common) (y : Int) :
    f.right (y+1) ≤ f.right y ∧ f.right y ≤ f.right (y+1)+f.l := by
  have hL := h.l2
  obtain ⟨j,p,lo,hi,rfl⟩ := f.row_split h y
  rw [show j+p*f.C+1=j+1+p*f.C by omega,f.right_period h,f.right_period h,
      f.right_at h lo hi]
  by_cases jh : j=f.H
  · have := h.h2
    rw [show j+1=f.C by unfold C;omega,f.right_end h]
    unfold l;omega
  · rw [f.right_at h (by omega) (by omega)]
    unfold l;omega

theorem staircase (h : f.Common) {i y : Int}
    (b : f.right (y+1) ≤ i) (t : i ≤ f.right y) :
    ∃ x j z p, f.Band x j z ∧ i=x-p*f.l ∧ y=j+p*f.C := by
  have hL := h.l2
  have hH := h.h2
  obtain ⟨j,p,lo,hi,rfl⟩ := f.row_split h y
  rw [show j+p*f.C+1=j+1+p*f.C by omega, f.right_period h] at b
  rw [f.right_period h, f.right_at h lo hi] at t
  let x := i+p*f.l
  by_cases jh : j=f.H
  · rw [show j+1=f.C by unfold C;omega,f.right_end h] at b
    refine ⟨x,j,-x+f.s j,p, Or.inl ?_, by unfold x;omega, rfl⟩
    unfold U x;omega
  rw [f.right_at h (by omega) (by omega)] at b
  by_cases j0 : j=0
  · refine ⟨x,j,f.t x+j,p, Or.inr ?_, by unfold x;omega, rfl⟩
    unfold V x;omega
  · refine ⟨x,j,-x+f.s j,p, Or.inl ?_, by unfold x;omega, rfl⟩
    unfold U x;omega

theorem right_e (h : f.Common) (y : Int) : f.right (y+f.e) ≤ f.right y + f.a := by
  have hw := h.w1
  have hl := h.l2
  have s1 := f.right_step h y
  have s2 := f.right_step h (y-1)
  rw [show y-1+1=y by omega] at s2
  unfold l at s1 s2
  unfold a
  rcases h.sign with e|e
  · rw [show y+f.e=y-1 by omega];omega
  · rw [e];omega

theorem endpoints (h : f.Common) {x y z : Int} (p : f.Band x y z) :
    x ≤ f.right y ∧ f.right (y+f.e) ≤ x+f.a := by
  have hw := h.w1
  have hl := h.l2
  have hh := h.h2
  have he := h.sign
  obtain ⟨xl,xu,yl,yu⟩ := f.bounds h p
  constructor
  · rcases p with ⟨_,_,l,u,_⟩|⟨_,_,_,_,_⟩
    · rw [f.right_at h l u];omega
    · by_cases h0 : y=0
      · rw [f.right_at h (by omega) (by omega)];omega
      · rw [show y= -1 by omega,f.right_before h];unfold l;omega
  · unfold a
    by_cases lo : y+f.e < 0
    · have h0 : y+f.e= -1 ∨ y+f.e= -2 := by omega
      rcases h0 with a|a
      · rw [a,f.right_before h];unfold l;omega
      · rw [a,f.right_before2 h];unfold l;omega
    by_cases up : f.H < y+f.e
    · rw [show y+f.e=f.C by unfold C;omega,f.right_end h];omega
    · rw [f.right_at h (by omega) (by omega)];omega

theorem ahead (h : f.Common) {x y z : Int} (p : f.Band x y z) (k : Nat) (hk : 1 ≤ k) :
    f.right (y+(k:Int)*f.e) ≤ x+(k:Int)*f.a := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simpa using (f.endpoints h p).2
    | succ k =>
      have ih := ih (by omega)
      have hr := f.right_e h (y+((k+1:Nat):Int)*f.e)
      rw [show ((k+1+1:Nat):Int)=((k+1:Nat):Int)+1 by omega,Int.add_mul,Int.add_mul,
          Int.one_mul,Int.one_mul,← Int.add_assoc]
      omega

theorem cut (h : f.Common) {x y z u v r : Int} (s : f.Band x y z) (t : f.Band u v r)
    (k : Nat) (hk : 1 ≤ k) (p : Int) :
    ∃ i j d q, f.Band i j d ∧
      Between x (i+f.a-q*f.l) (u+((k:Int)+1)*f.a-p*f.l) ∧
      Between y (j+f.e+q*f.C) (v+((k:Int)+1)*f.e+p*f.C) := by
  let b := fun j => f.right (j-f.e)+f.a
  have dec : ∀ j, b (j+1) ≤ b j := by
    intro j
    have := f.right_step h (j-f.e)
    unfold b
    rw [show j+1-f.e=j-f.e+1 by omega]
    omega
  have left : x ≤ b y := by
    have := (f.endpoints h s).1
    have rr := f.right_e h (y-f.e)
    rw [show y-f.e+f.e=y by omega] at rr
    unfold b
    omega
  have rhs : b (v+((k:Int)+1)*f.e+p*f.C) ≤ u+((k:Int)+1)*f.a-p*f.l := by
    have := f.ahead h t k hk
    unfold b
    rw [show v+((k:Int)+1)*f.e+p*f.C-f.e=v+(k:Int)*f.e+p*f.C by grind only,
        f.right_period h, Int.add_mul,Int.one_mul]
    omega
  obtain ⟨i,j,hi,hj,lb,ub⟩ := bridge b dec left rhs
  unfold b at lb ub
  rw [show j+1-f.e=j-f.e+1 by omega] at lb
  obtain ⟨i',j',d,q,hd,ii,jj⟩ := f.staircase h
    (show f.right (j-f.e+1) ≤ i-f.a by omega) (by omega)
  refine ⟨i',j',d,q,hd,?_,?_⟩
  · rw [show i'+f.a-q*f.l=i by omega];exact hi
  · rw [show j'+f.e+q*f.C=j by omega];exact hj

theorem all_nat (hv : f.Valid) (hl : f.L%2=0) (hw : f.w%2=1) (k : Nat) (p : Int) :
    f.Contact k p := by
  induction k generalizing p with
  | zero => simpa using f.same hv.1 p
  | succ k ih =>
    by_cases hk : k=0
    · simpa [hk] using f.neighbor hv hl hw p
    intro x y z u v r h1 h2
    obtain ⟨i,j,d,q,hd,hex,hey⟩ := f.cut hv.1 h1 h2 k (by omega) p
    have a1 := f.neighbor hv hl hw q x y z i j d h1 hd
    have a2 := ih (p-q) i j d u v r hd h2
    simp only [Int.one_mul,Int.sub_mul] at a1 a2
    have xe := abs_add hex
    have ye := abs_add hey
    rw [show i+f.a-q*f.l-x=i+(f.a-q*f.l)-x by omega,
        show u+((k:Int)+1)*f.a-p*f.l-(i+f.a-q*f.l)=
          u+((k:Int)*f.a-(p*f.l-q*f.l))-i by grind only,
        show u+((k:Int)+1)*f.a-p*f.l-x=u+(((k+1:Nat):Int)*f.a-p*f.l)-x by
          rw [show ((k+1:Nat):Int)=(k:Int)+1 by omega];omega] at xe
    rw [show j+f.e+q*f.C-y=j+(f.e+q*f.C)-y by omega,
        show v+((k:Int)+1)*f.e+p*f.C-(j+f.e+q*f.C)=
          v+((k:Int)*f.e+(p*f.C-q*f.C))-j by grind only,
        show v+((k:Int)+1)*f.e+p*f.C-y=v+(((k+1:Nat):Int)*f.e+p*f.C)-y by
          rw [show ((k+1:Nat):Int)=(k:Int)+1 by omega];omega] at ye
    have za := ab_ge (d+(f.A+q*f.B)-z)
    have zb := ab_ge (r+((k:Int)*f.A+(p*f.B-q*f.B))-d)
    have zz : ((k+1:Nat):Int)*f.A=(k:Int)*f.A+f.A := by
      rw [show ((k+1:Nat):Int)=(k:Int)+1 by omega, Int.add_mul,Int.one_mul]
    rw [zz]
    rcases Int.le_total (r+((k:Int)*f.A+f.A+p*f.B)-z) 0 with h|h
    · rw [ab_neg h];omega
    · rw [ab_pos h];omega

theorem all (hv : f.Valid) (hl : f.L%2=0) (hw : f.w%2=1) (k p : Int) :
    f.Contact k p := by
  by_cases h : 0 ≤ k
  · have := f.all_nat hv hl hw k.toNat p
    rw [Int.toNat_of_nonneg h] at this
    exact this
  · have := f.all_nat hv hl hw (-k).toNat (-p)
    rw [Int.toNat_of_nonneg (by omega : 0 ≤ -k)] at this
    unfold Contact at *
    have hf := f.flip this
    refine Eq.mp ?_ hf
    congr 1 <;> grind only

end Frame
end DoubleEven
