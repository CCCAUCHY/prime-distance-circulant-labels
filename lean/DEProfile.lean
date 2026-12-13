import Std

/- Explicit integer strip data. This module uses no external analytic input. -/
namespace DoubleEven

def ab (x : Int) : Int := x.natAbs

theorem ab_pos {x : Int} (hx : 0 ≤ x) : ab x = x := by unfold ab; omega
theorem ab_neg {x : Int} (hx : x ≤ 0) : ab x = -x := by unfold ab; omega
theorem ab_ge (x : Int) : x ≤ ab x ∧ -x ≤ ab x := by unfold ab; omega
theorem ab_sym (x : Int) : ab (-x) = ab x := by unfold ab; omega

structure Frame where
  L : Int
  H : Int
  w : Int
  e : Int
  s : Int → Int
  t : Int → Int
  S : Int
  T : Int
  D : Int

namespace Frame
variable (f : Frame)
abbrev l := f.L+1
abbrev C := f.H+1
abbrev a := f.L+1+f.w
abbrev B := f.S+2-f.T
abbrev A := f.D-f.B

def Lip (u : Int → Int) (N : Int) : Prop :=
  ∀ i j : Int, 0 ≤ i → i ≤ j → j ≤ N → i-j ≤ u j-u i ∧ u j-u i ≤ j-i

structure Common : Prop where
  l2 : 2 ≤ f.L
  h2 : 2 ≤ f.H
  w1 : 1 ≤ f.w
  sign : f.e = -1 ∨ f.e = 1
  s0 : f.s 0 = 0
  sH : f.s f.H = f.S
  t0 : f.t 0 = 0
  tL : f.t f.L = f.T
  sLip : Lip f.s f.H
  tLip : Lip f.t f.L
  mono : ∀ i j : Int, 0 ≤ i → i ≤ j → j ≤ f.L → f.t i ≤ f.t j
  amod : f.A % 6 = 3
  bmod : f.B % 6 = 0

def Ramp (u : Int → Int) (N z m M : Int) : Prop :=
  ∀ i j : Int, 0 ≤ i → i ≤ j → j ≤ N →
   (m ≤ u j - u i ∨ m+(j-i)-z ≤ u j-u i) ∧
   (u j-u i ≤ M ∨ u j-u i ≤ M+(j-i)-z)

structure First : Prop where
  w5 : 5 ≤ f.w
  valS : f.S=0
  valT : f.T=2
  valD : f.D=3
  flat : ∀ i, 0 ≤ i → i ≤ f.H → f.s i=0
  shape : 4 ≤ f.H+1+f.e ∨ (f.H=2 ∧ f.e = -1 ∧
    ∀ i, 0 ≤ i → i ≤ f.L → (f.t i=2 ∨ i-f.t i≤f.w-3) ∧
                                  (f.t i=0 ∨ f.L+1-f.w≤i-f.t i))

structure Second : Prop where
  w7 : 7 ≤ f.w
  hi : 2*(f.w-1) ≤ f.L
  h : f.H=2
  e : f.e = -1
  valS : -2 ≤ f.S ∧ f.S ≤ 2
  valT : 4 ≤ f.T ∧ 2*f.T ≤ f.L
  valD : f.D=3
  low : Ramp f.t f.L (f.w-1) 2 3
  high : Ramp f.t f.L f.w 2 3
  rem : Ramp f.t f.L (f.L+1-f.w) (f.T-3) (f.T-2)
  aux : Ramp f.t f.L (f.L-f.w) (f.T-3) (f.T-2)

structure UnitCase : Prop where
  w : f.w=1
  l6 : 6 ≤ f.L
  h6 : 6 ≤ f.H
  s1 : f.s 1=1
  mode : (f.e = 1 ∧ f.S=2 ∧ f.T=4 ∧ f.D=3 ∧ f.s (f.H-1)=2 ∧
           (∀ i j, 0 ≤ i → i ≤ j → j ≤ f.H → f.s i ≤ f.s j)) ∨
         (f.e = -1 ∧ 8 ≤ f.H ∧ f.S = -2 ∧ f.T=6 ∧ f.D = -3 ∧ f.s (f.H-1) = -3)

def Valid : Prop := f.Common ∧ (f.First ∨ f.Second ∨ f.UnitCase)

theorem limits (h : f.Common) :
    -f.H ≤ f.S ∧ f.S ≤ f.H ∧ 0 ≤ f.T ∧ f.T ≤ f.L := by
  have h1 := h.sLip 0 f.H (by omega) (by have:=h.h2;omega) (by omega)
  have h2 := h.tLip 0 f.L (by omega) (by have:=h.l2;omega) (by omega)
  have h3 := h.mono 0 f.L (by omega) (by have:=h.l2;omega) (by omega)
  rw [h.s0, h.sH] at h1
  rw [h.t0, h.tL] at h2 h3
  omega

end Frame
open Frame

def first (L H w e : Int) : Frame :=
  let c := if 4 ≤ H+1+e then 0 else max 0 (L+1-w)
  ⟨L,H,w,e,fun _ => 0,fun i => min 2 (max 0 (i-c)),0,2,3⟩

theorem first_ok (L H w e : Int) (hl : 2 ≤ L) (hh : 2 ≤ H) (hw : 5 ≤ w)
    (he : e = -1 ∨ e = 1) (hs : 4 ≤ H+1+e ∨ (H=2 ∧ e = -1 ∧ L ≤ 2*w-4)) :
    (first L H w e).Valid := by
  unfold Valid
  refine ⟨?_, Or.inl ?_⟩
  · constructor <;> simp only [first, Lip, A, B] <;> intros <;> (try split) <;> omega
  · constructor <;> simp only [first] <;> try omega
    · exact fun _ _ _ => trivial
    rcases hs with h|⟨h1,h2,h3⟩
    · exact Or.inl h
    right
    refine ⟨h1,h2,?_⟩
    intro i hi hj
    (try split) <;> omega

def third (L H : Int) : Frame :=
  ⟨L,H,1,1,fun j => min 2 j,fun i => min 4 i,2,4,3⟩

def fourth (L H : Int) : Frame :=
  ⟨L,H,1,-1,fun j => if j=0 then 0 else if j=H then -2 else max (-3) (2-j),
    fun i => min 6 i,-2,6,-3⟩

theorem third_ok (L H : Int) (hl : 6 ≤ L) (hh : 6 ≤ H) : (third L H).Valid := by
  refine ⟨?_, Or.inr (Or.inr ?_)⟩
  · constructor <;> dsimp only [third, Lip, A, B] <;> intros <;> omega
  · constructor <;> dsimp only [third] <;> try omega
    left
    refine ⟨rfl,rfl,rfl,rfl,by omega,?_⟩
    intros
    omega

theorem fourth_ok (L H : Int) (hl : 6 ≤ L) (hh : 8 ≤ H) : (fourth L H).Valid := by
  refine ⟨?_, Or.inr (Or.inr ?_)⟩
  · constructor <;> dsimp only [fourth, Lip, A, B] <;> intros <;>
      (repeat first | omega | split)
  · constructor <;> dsimp only [fourth] <;> try omega

theorem slope (L w : Int) (hw : 7 ≤ w) (hL : 2*(w-1) ≤ L)
    (he : L%2=0) (ho : w%2=1) :
    let T := 2*((L-1)/(w-1)+1)
    4 ≤ T ∧ 2*T ≤ L ∧ 2*L ≤ T*(w-1) ∧ T*w ≤ 3*L := by
  let j := (L-1)/(w-1)
  have hj : 1 ≤ j := (Int.le_ediv_iff_mul_le (by omega : 0 < w-1)).mpr (by omega)
  have h1 : j*(w-1) ≤ L-1 :=
    (Int.le_ediv_iff_mul_le (by omega : 0 < w-1)).mp (Int.le_refl j)
  have h2 : L-1 < (j+1)*(w-1) :=
    (Int.ediv_lt_iff_lt_mul (by omega : 0 < w-1)).mp (show j<j+1 by omega)
  let T := 2*(j+1)
  have lb : 2*L ≤ T*(w-1) := by
    rw [show T*(w-1)=2*((j+1)*(w-1)) by unfold T; grind only]
    omega
  have ub : T*w ≤ 3*L := by
    by_cases hj1 : j=1
    · rw [show T=4 by unfold T;omega]
      omega
    have heven : j*(w-1)=2*(j*(w/2)) := by
      have : w-1=2*(w/2) := by omega
      rw [this]
      grind only
    have le : j*(w-1)+2 ≤ L := by omega
    have aux := Int.mul_nonneg (show 0 ≤ j-2 by omega) (show 0 ≤ w-3 by omega)
    rw [show T*w=3*(j*(w-1)+2)-(j-2)*(w-3) by unfold T; grind only]
    omega
  have ht : 4 ≤ T := by unfold T; omega
  have hm := Int.mul_le_mul_of_nonneg_left (show 6 ≤ w by omega) (show 0 ≤ T by omega)
  exact ⟨ht,by change 2*T ≤ L; omega,lb,ub⟩

def cut (L T i : Int) := (T*i)/L

theorem cut_err {L T : Int} (hl : 0 < L) (i : Int) :
    cut L T i * L ≤ T*i ∧ T*i < cut L T i * L + L := by
  constructor
  · exact (Int.le_ediv_iff_mul_le hl).mp (Int.le_refl _)
  · rw [show cut L T i * L + L = (cut L T i + 1)*L by grind only]
    exact (Int.ediv_lt_iff_lt_mul hl).mp (show cut L T i < cut L T i+1 by omega)

theorem cut_bounds {L T i j u v : Int} (hl : 0 < L)
    (lo : u*L ≤ T*(j-i)) (hi : T*(j-i) ≤ v*L) :
    u ≤ cut L T j-cut L T i ∧ cut L T j-cut L T i ≤ v := by
  have ei := cut_err (T:=T) hl i
  have ej := cut_err (T:=T) hl j
  rw [Int.mul_sub] at lo hi
  constructor
  · by_cases h : u ≤ cut L T j-cut L T i
    · exact h
    have aux := Int.mul_le_mul_of_nonneg_right
      (show cut L T j-cut L T i+1 ≤ u by omega) (show 0 ≤ L by omega)
    rw [Int.add_mul,Int.sub_mul,Int.one_mul] at aux
    omega
  · by_cases h : cut L T j-cut L T i ≤ v
    · exact h
    have aux := Int.mul_le_mul_of_nonneg_right
      (show v+1 ≤ cut L T j-cut L T i by omega) (show 0 ≤ L by omega)
    rw [Int.add_mul,Int.sub_mul,Int.one_mul] at aux
    omega

theorem cut_mono_lip {L T : Int} (hl : 0 < L) (ht : 0 ≤ T) (tle : T ≤ L)
    (i j : Int) (h : i ≤ j) :
    0 ≤ cut L T j - cut L T i ∧ cut L T j - cut L T i ≤ j-i := by
  apply cut_bounds hl
  · rw [Int.zero_mul]
    exact Int.mul_nonneg ht (by omega)
  · rw [Int.mul_comm (j-i)]
    exact Int.mul_le_mul_of_nonneg_right tle (by omega)

theorem cut_ramp {L T z m M : Int} (hl : 0 < L) (ht : 0 ≤ T) (tle : T ≤ L)
    (lo : m*L ≤ T*z) (hi : T*z ≤ M*L) : Ramp (cut L T) L z m M := by
  intro i j _ hij _
  obtain ⟨a,b⟩ := cut_bounds (i:=i) (j:=i+z) (T:=T) (u:=m) (v:=M) hl
    (by rw [show i+z-i=z by omega]; exact lo)
    (by rw [show i+z-i=z by omega]; exact hi)
  by_cases h : i+z ≤ j
  · have := cut_mono_lip hl ht tle (i+z) j h
    exact ⟨Or.inl (by omega),Or.inr (by omega)⟩
  · have := cut_mono_lip hl ht tle j (i+z) (by omega)
    exact ⟨Or.inr (by omega),Or.inl (by omega)⟩

def second (L w : Int) : Frame :=
  let T := 2*((L-1)/(w-1)+1)
  let S := T%6 - 2
  ⟨L,2,w,-1,fun j => (S/2)*j,cut L T,S,T,3⟩

theorem second_ok (L w : Int) (hw : 7 ≤ w) (hL : 2*(w-1) ≤ L)
    (he : L%2=0) (ho : w%2=1) : (second L w).Valid := by
  let T := 2*((L-1)/(w-1)+1)
  let S := T%6 - 2
  obtain ⟨a,b,c,d⟩ := slope L w hw hL he ho
  change 4 ≤ T at a
  change 2*T ≤ L at b
  change 2*L ≤ T*(w-1) at c
  change T*w ≤ 3*L at d
  have hlt : 0 < L := by omega
  have t0 : 0 ≤ T := by omega
  have tle : T ≤ L := by omega
  have hs : S = -2 ∨ S=0 ∨ S=2 := by unfold S T;omega
  have ri := cut_ramp (z:=w-1) (m:=2) (M:=3) hlt t0 tle c
    (by rw [Int.mul_sub,Int.mul_one];omega)
  have rj := cut_ramp (z:=w) (m:=2) (M:=3) hlt t0 tle
    (by rw [Int.mul_sub,Int.mul_one] at c;omega) d
  have rk := cut_ramp (z:=L+1-w) (m:=T-3) (M:=T-2) hlt t0 tle
    (by rw [Int.sub_mul,Int.mul_sub,Int.mul_add,Int.mul_one];omega)
    (by rw [Int.sub_mul,Int.mul_sub,Int.mul_add,Int.mul_one];rw [Int.mul_sub,Int.mul_one] at c;omega)
  have rm := cut_ramp (z:=L-w) (m:=T-3) (M:=T-2) hlt t0 tle
    (by rw [Int.sub_mul,Int.mul_sub];omega)
    (by rw [Int.sub_mul,Int.mul_sub];rw [Int.mul_sub,Int.mul_one] at c;omega)
  have hsL : Lip (fun j => (S/2)*j) 2 := by
    intro i j _ h _
    rcases hs with h'|h'|h' <;> rw [h'] <;> simp only [show (-2:Int)/2= -1 by decide,show (2:Int)/2=1 by decide, show (0:Int)/2=0 by decide,Int.neg_mul,Int.one_mul,Int.zero_mul] <;> omega
  have htL : Lip (cut L T) L := by
    intro i j _ h _
    have := cut_mono_lip hlt t0 tle i j h
    omega
  have hc : (second L w).Common := by
    refine ⟨by change 2≤L;omega,by change (2:Int)≤2;decide,by change 1≤w;omega,Or.inl rfl,
      Int.mul_zero _,?_,?_,?_,hsL,htL,?_,?_,?_⟩
    · change S/2*2=S; omega
    · change T*0/L=0; rw [Int.mul_zero,Int.zero_ediv]
    · exact Int.mul_ediv_cancel T (b:=L) (by omega)
    · intro i j _ h _
      change cut L T i ≤ cut L T j
      have := cut_mono_lip hlt t0 tle i j h
      omega
    · change (3-(T%6-2+2-T))%6=3;omega
    · change (T%6-2+2-T)%6=0;omega
  exact ⟨hc,Or.inr (Or.inl ⟨hw,hL,rfl,rfl,by change -2≤S ∧ S≤2; omega,⟨a,b⟩,rfl,
    ri,rj,rk,rm⟩)⟩

end DoubleEven
