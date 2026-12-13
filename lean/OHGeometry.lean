import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Prime.Basic

/- Odd-height lattice lemma. All coordinates and cuts are integer-valued. -/
namespace OddHeight
namespace LatticeAux


/-- Use the (n+1)^2 pairs (i,j) in the square, sheared by floor(i/2).
    The shear bounds both vertical displacement and diagonal displacement. -/
theorem pigeon (a : ℤ) (M n : ℕ) (hn : 7 ≤ n) (lo : n*n ≤ M)
    (hi : M < (n+1)*(n+1)) :
    ∃ p b q : ℤ, 0 < p ∧ p ≤ 2*(n:ℤ)-2 ∧
      q = a*p - (M:ℤ)*b ∧ q ≤ 2*(n:ℤ)-2 ∧ p-q ≤ 2*(n:ℤ)-2 := by
  have ho : (n:ℤ) < (M:ℤ) := by
    have h := Nat.mul_le_mul_right n hn
    omega
  have hp : (0:ℤ) < M := by omega
  let f (x : Fin (n+1) × Fin (n+1)) : ℤ :=
    a*(x.1.val:ℤ) - (x.2.val:ℤ) - (x.1.val:ℤ)/2
  let F (x : Fin (n+1) × Fin (n+1)) : Fin M :=
    ⟨(f x % (M:ℤ)).toNat, by
      have := Int.emod_lt_of_pos (f x) hp
      omega⟩
  have hx : ∃ x y, x ≠ y ∧ F x = F y := by
    by_contra bad
    have inj : Function.Injective F := by
      intro x y eq
      by_contra ne
      exact bad ⟨x,y,ne,eq⟩
    have hc := Fintype.card_le_of_injective F inj
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at hc
    exact (not_le_of_gt hi) hc
  obtain ⟨x,y,ne,eq,ord⟩ : ∃ x y, x ≠ y ∧ F x = F y ∧ y.1.val ≤ x.1.val := by
    obtain ⟨x,y,ne,eq⟩ := hx
    rcases le_total y.1.val x.1.val with h|h
    · exact ⟨x,y,ne,eq,h⟩
    · exact ⟨y,x,Ne.symm ne,eq.symm,h⟩
  have rem : f x % (M:ℤ) = f y % (M:ℤ) := by
    have e := congrArg Fin.val eq
    change (f x % (M:ℤ)).toNat = (f y % (M:ℤ)).toNat at e
    have l := Int.emod_nonneg (f x) hp.ne'
    have r := Int.emod_nonneg (f y) hp.ne'
    omega
  let b := f x / (M:ℤ) - f y / (M:ℤ)
  have dif : f x - f y = (M:ℤ)*b := by
    have l := Int.emod_add_mul_ediv (f x) (M:ℤ)
    have r := Int.emod_add_mul_ediv (f y) (M:ℤ)
    unfold b
    rw [Int.mul_sub]
    omega
  let p := (x.1.val:ℤ) - y.1.val
  let q := (x.2.val:ℤ) - y.2.val + (x.1.val:ℤ)/2 - (y.1.val:ℤ)/2
  have rel : q = a*p - (M:ℤ)*b := by
    rw [← dif]
    unfold q p f
    rw [Int.mul_sub]
    omega
  have pos : 0 < p := by
    by_contra bad
    have zero : p = 0 := by unfold p at *; omega
    rw [zero,Int.mul_zero] at rel
    have bound : -(M:ℤ) < q ∧ q < (M:ℤ) := by
      unfold p at zero
      unfold q
      omega
    have bz : b = 0 := by
      rcases lt_trichotomy b 0 with neg|e|pos
      · have t := Int.mul_le_mul_of_nonneg_left (show b ≤ -1 by omega) hp.le
        rw [Int.mul_neg_one] at t
        omega
      · exact e
      · have t := Int.mul_le_mul_of_nonneg_left (show 1 ≤ b by omega) hp.le
        rw [Int.mul_one] at t
        omega
    rw [bz,Int.mul_zero] at rel
    unfold p at zero
    unfold q at rel
    exact ne (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
  refine ⟨p,b,q,pos,?_,rel,?_,?_⟩ <;> unfold p q at * <;> omega

theorem shrink {x g L : ℤ} (hg : 0 < g) (hl : 0 ≤ L) (bound : x*g ≤ L) :
    x ≤ L := by
  by_cases neg : x ≤ 0
  · omega
  have h := Int.mul_le_mul_of_nonneg_left (show 1 ≤ g by omega) (show 0 ≤ x by omega)
  rw [Int.mul_one] at h
  omega

/-- Divide the two coefficients of the short vector by their common gcd. -/
theorem primitive (a : ℤ) (M n : ℕ) (hn : 7 ≤ n) (lo : n*n ≤ M)
    (hi : M < (n+1)*(n+1)) :
    ∃ p b q : ℤ, 0 < p ∧ p ≤ 2*(n:ℤ)-2 ∧
      q = a*p - (M:ℤ)*b ∧ q ≤ 2*(n:ℤ)-2 ∧ p-q ≤ 2*(n:ℤ)-2 ∧ p.gcd b = 1 := by
  obtain ⟨p,b,q,hp,hp',eq,hq,hd⟩ := pigeon a M n hn lo hi
  let g := (p.gcd b:ℤ)
  have h := Int.gcd_pos_of_ne_zero_left b hp.ne'
  have hg : 0 < g := by unfold g; omega
  have ep : p/g*g = p := Int.ediv_mul_cancel (Int.gcd_dvd_left p b)
  have eb : b/g*g = b := Int.ediv_mul_cancel (Int.gcd_dvd_right p b)
  let y := a*(p/g) - (M:ℤ)*(b/g)
  have ey : y*g = q := by
    unfold y
    rw [Int.sub_mul, Int.mul_assoc, Int.mul_assoc, ep, eb, eq]
  have ed : (p/g-y)*g = p-q := by rw [Int.sub_mul,ep,ey]
  have pos : 0 < p/g := by
    by_contra bad
    have u := Int.mul_le_mul_of_nonneg_right (show p/g ≤ 0 by omega) hg.le
    rw [Int.zero_mul,ep] at u
    omega
  refine ⟨p/g,b/g,y,pos,shrink hg (by omega) ?_,rfl,shrink hg (by omega) ?_,
    shrink hg (by omega) ?_,Int.gcd_div_gcd_div_gcd h⟩
  · rwa [ep]
  · rwa [ey]
  · rwa [ed]

theorem wide {M n R : ℤ} (hm : 49 ≤ M) (hn : n*n ≤ M)
    (hr : 4 ≤ R) (hb : R ≤ 2*n-2) : 3*R*R < M*(R-3) := by
  by_cases small : R ≤ 12
  · have h := Int.mul_nonneg (show 0 ≤ R-4 by omega) (show 0 ≤ 12-R by omega)
    have k := Int.mul_le_mul_of_nonneg_right hm (show 0 ≤ R-3 by omega)
    grind only
  · have prod := Int.mul_nonneg (show 0 ≤ 2*n-(R+2) by omega) (show 0 ≤ 2*n+(R+2) by omega)
    have sq : (R+2)*(R+2) ≤ 4*M := by grind only
    have k := Int.mul_le_mul_of_nonneg_right sq (show 0 ≤ R-3 by omega)
    have j := Int.mul_nonneg (Int.mul_nonneg (show 0 ≤ R by omega) (show 0 ≤ R by omega)) (show 0 ≤ R-12 by omega)
    have t := Int.mul_nonneg (show 0 ≤ R-10 by omega) (show 0 ≤ R+2 by omega)
    grind only

/-- The congruence class of a level is prescribed. In the long-vector case
    the open interval for its M-multiple has length greater than 3*M. -/
theorem level {M n r s e : ℤ} (hm : 49 ≤ M) (hn : n*n ≤ M)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hb : r+s ≤ 2*n-2)
    (short : r+s ≤ 3 → ∃ j : ℤ, -s < e+3*j ∧ e+3*j < r) :
    ∃ j : ℤ, 3*s*(r+s)-s*M < M*(e+3*j) ∧ M*(e+3*j) < r*M-3*r*(r+s) := by
  by_cases sm : r+s ≤ 3
  · obtain ⟨j,low,high⟩ := short sm
    have l := Int.mul_le_mul_of_nonneg_left (show 1 ≤ s+(e+3*j) by omega)
      (show 0 ≤ M by omega)
    have h := Int.mul_le_mul_of_nonneg_left (show 1 ≤ r-(e+3*j) by omega)
      (show 0 ≤ M by omega)
    have u := Int.mul_le_mul (show 3*s ≤ 9 by omega) sm (by omega) (by omega)
    have v := Int.mul_le_mul (show 3*r ≤ 9 by omega) sm (by omega) (by omega)
    exact ⟨j,by grind only,by grind only⟩
  · have diff := wide hm hn (show 4 ≤ r+s by omega) hb
    let t := 3*s*(r+s)-s*M-M*e
    have pos : 0 < 3*M := by omega
    have low := Int.emod_nonneg t pos.ne'
    have high := Int.emod_lt_of_pos t pos
    have decomp := Int.emod_add_mul_ediv t (3*M)
    refine ⟨t/(3*M)+1,?_,?_⟩ <;> unfold t at * <;> grind only

/-- Move the first coordinate into [1,3*r], then use the determinant
    invariant to bound the other coordinate and their sum. -/
theorem slidePos {M r s x y z : ℤ}
    (hm : 0 < M) (hr : 0 ≤ r) (hs : 0 ≤ s) (hz : 0 ≤ z)
    (eq : r*y-s*x = M*z)
    (low : 3*s*(r+s)-s*M < M*z) (high : M*z < r*M-3*r*(r+s)) :
    ∃ i : ℤ, 0 < x+3*r*i ∧ 0 < y+3*s*i ∧ x+3*r*i+(y+3*s*i) < M := by
  have nn := Int.mul_nonneg hm.le hz
  have pos : 0 < r := by
    by_contra bad
    have e : r = 0 := by omega
    rw [e] at high
    grind only
  let i := -((x-1)/(3*r))
  have d := Int.emod_add_mul_ediv (x-1) (3*r)
  have l := Int.emod_nonneg (x-1) (show 3*r ≠ 0 by omega)
  have u := Int.emod_lt_of_pos (x-1) (show 0 < 3*r by omega)
  have cut : x+3*r*i = (x-1)%(3*r) + 1 := by unfold i; grind only
  have hx : 0 < x+3*r*i := by omega
  have hy : 0 < s*(x+3*r*i) + M*z := by
    by_cases sp : 0 < s
    · have h := Int.mul_pos sp hx
      omega
    · have se : s = 0 := by omega
      rw [se] at low ⊢
      grind only
  have bnd := Int.mul_le_mul_of_nonneg_left (show x+3*r*i ≤ 3*r by omega)
    (show 0 ≤ r+s by omega)
  refine ⟨i,hx,Int.lt_of_mul_lt_mul_left (a:=r) ?_ hr,
    Int.lt_of_mul_lt_mul_left (a:=r) ?_ hr⟩ <;> grind only

theorem slide {M r s x y z : ℤ}
    (hm : 0 < M) (hr : 0 ≤ r) (hs : 0 ≤ s) (eq : r*y-s*x = M*z)
    (low : 3*s*(r+s)-s*M < M*z) (high : M*z < r*M-3*r*(r+s)) :
    ∃ i : ℤ, 0 < x+3*r*i ∧ 0 < y+3*s*i ∧ x+3*r*i+(y+3*s*i) < M := by
  rcases le_total 0 z with h|h
  · exact slidePos hm hr hs h eq low high
  · obtain ⟨i,u,v,w⟩ := slidePos (x:=y) (y:=x) (z:=-z) hm hs hr
      (by omega) (by grind only) (by grind only) (by grind only)
    exact ⟨i,v,u,by omega⟩

/-- A point of the correct affine coset on a prescribed determinant level. -/
theorem liftLevel {a M p b q : ℤ} (rel : q = a*p - M*b)
    (g : p.gcd b = 1) (j : ℤ) :
    ∃ u v w : ℤ, u%3 = 1 ∧ a*u = 3*w*M+v ∧ p*v-q*u = M*(b+3*j) := by
  have bez := Int.gcd_eq_gcd_ab p b
  rw [g,Int.natCast_one] at bez
  let u := 1+3*(p.gcdB b*j)
  let w := -(p.gcdA b*j)
  have e : b*u-3*p*w = b+3*j := by
    have aux := congrArg (fun t : ℤ => t*j) bez
    unfold u w
    grind only
  refine ⟨u,a*u-3*w*M,w,?_,?_,?_⟩
  · unfold u
    omega
  · omega
  · rw [rel,← e]
    grind only

def Hit (a M : ℤ) : Prop :=
  ∃ u v w : ℤ, M < u ∧ u < v ∧ v < 2*M ∧ u%3 = 1 ∧ a*u = 3*w*M+v

theorem finish {a M p b q u v w : ℤ} (rel : q = a*p-M*b)
    (mo : u%3 = 1) (eq : a*u = 3*w*M+v) (i : ℤ)
    (x : M < u+3*p*i) (y : u+3*p*i < v+3*q*i) (z : v+3*q*i < 2*M) :
    Hit a M := by
  refine ⟨u+3*p*i,v+3*q*i,w+b*i,x,y,z,?_,?_⟩
  · rw [Int.mul_assoc]
    omega
  · rw [rel]
    grind only

/-- Strict interior determinant levels in the three possible directions. -/
def Interior (p q z : ℤ) : Prop :=
  (q ≤ 0 → p-q < z ∧ z < 2*p-2*q) ∧
  (0 ≤ q → q ≤ p → p-q < z ∧ z < 2*p-q) ∧
  (p ≤ q → 2*p-2*q < z ∧ z < 2*p-q)

def Short (p b q : ℤ) : Prop :=
  p ≤ 3 → q ≤ 3 → p-q ≤ 3 → ∃ j : ℤ, Interior p q (b+3*j)

/-- The short-vector table. Its possible interior levels are b and b+3. -/
theorem short {a d p b q : ℤ} (ha : 4 ≤ a) (hd : 5 ≤ d) (odd : d%2 = 1)
    (s1 : a+1 < d ∨ d+1 < a) (s3 : d+3 ≠ a) (s4 : a ≠ 2*d+1)
    (hp : 0 < p) (rel : q = a*p-(a+d)*b) : Short p b q := by
  intro lp lq lk
  have pos : 0 < b := by
    by_contra bad
    have h := Int.mul_le_mul_of_nonneg_left (show 1 ≤ p by omega) (show 0 ≤ a by omega)
    have k := Int.mul_le_mul_of_nonneg_left (show b ≤ 0 by omega) (show 0 ≤ a+d by omega)
    grind only
  have lt : b < p := by
    by_contra bad
    have h := Int.mul_le_mul_of_nonneg_left (show 1 ≤ p by omega) (show 0 ≤ d by omega)
    have k := Int.mul_le_mul_of_nonneg_left (show p ≤ b by omega) (show 0 ≤ a+d by omega)
    grind only
  have cases : (p = 2 ∧ b = 1 ∧ q = a-d) ∨
      (p = 3 ∧ b = 1 ∧ q = 2*a-d) ∨ (p = 3 ∧ b = 2 ∧ q = a-2*d) := by
    have h : (p = 2 ∧ b = 1) ∨ (p = 3 ∧ b = 1) ∨ (p = 3 ∧ b = 2) := by omega
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> grind only
  have table : Interior p q b ∨ Interior p q (b+3) := by
    unfold Interior
    omega
  rcases table with h|h
  · exact ⟨0,by simpa using h⟩
  · exact ⟨1,by simpa using h⟩

/-- For the three gaps X = u-M, Y = v-u, Z = 2*M-v, choose a direction
    in which two of the gaps have nonnegative increments. Apply the same
    integer cut to that pair. The sum of the three gaps is always M. -/
theorem triangle {a M n p b q : ℤ} (hm : 49 ≤ M) (hn : n*n ≤ M)
    (hp : 0 < p) (hp' : p ≤ 2*n-2) (rel : q = a*p-M*b)
    (hq : q ≤ 2*n-2) (hd : p-q ≤ 2*n-2) (g : p.gcd b = 1)
    (sm : Short p b q) : Hit a M := by
  have pos : 0 < M := by omega
  by_cases neg : q ≤ 0
  · -- The gaps X,Z increase with slopes p,-q.
    have sh : p + -q ≤ 3 → ∃ j : ℤ, -(-q) < 2*p-q-b+3*j ∧ 2*p-q-b+3*j < p := by
      intro h
      obtain ⟨j,hj⟩ := sm (by omega) (by omega) (by omega)
      have := hj.1 neg
      exact ⟨-j,by omega⟩
    obtain ⟨j,l,h⟩ := level hm hn hp.le (show 0 ≤ -q by omega) (by omega) sh
    obtain ⟨u,v,w,mo,eq,e⟩ := liftLevel rel g (-j)
    have det : p*(2*M-v)-(-q)*(u-M) = M*(2*p-q-b+3*j) := by grind only
    obtain ⟨i,hx,hz,hs⟩ := slide pos hp.le (show 0 ≤ -q by omega) det l h
    exact finish rel mo eq i (by grind only) (by grind only) (by grind only)
  by_cases mid : q ≤ p
  · -- Reverse the direction. The gaps Y,Z have slopes p-q,q.
    have sh : p-q+q ≤ 3 → ∃ j : ℤ, -q < 2*p-2*q-b+3*j ∧ 2*p-2*q-b+3*j < p-q := by
      intro h
      obtain ⟨j,hj⟩ := sm (by omega) (by omega) (by omega)
      have := hj.2.1 (by omega) mid
      exact ⟨-j,by omega⟩
    obtain ⟨j,l,h⟩ := level hm hn (show 0 ≤ p-q by omega) (show 0 ≤ q by omega) (by omega) sh
    obtain ⟨u,v,w,mo,eq,e⟩ := liftLevel rel g (-j)
    have det : (p-q)*(2*M-v)-q*(v-u) = M*(2*p-2*q-b+3*j) := by grind only
    obtain ⟨i,hy,hz,hs⟩ := slide pos (show 0 ≤ p-q by omega) (show 0 ≤ q by omega) det l h
    exact finish rel mo eq (-i) (by grind only) (by grind only) (by grind only)
  · -- The gaps X,Y have slopes p,q-p.
    have sh : p+(q-p) ≤ 3 → ∃ j : ℤ, -(q-p) < b+q-p+3*j ∧ b+q-p+3*j < p := by
      intro h
      obtain ⟨j,hj⟩ := sm (by omega) (by omega) (by omega)
      have := hj.2.2 (by omega)
      exact ⟨j,by omega⟩
    obtain ⟨j,l,h⟩ := level hm hn hp.le (show 0 ≤ q-p by omega) (by omega) sh
    obtain ⟨u,v,w,mo,eq,e⟩ := liftLevel rel g j
    have det : p*(v-u)-(q-p)*(u-M) = M*(b+q-p+3*j) := by grind only
    obtain ⟨i,hx,hy,hs⟩ := slide pos hp.le (show 0 ≤ q-p by omega) det l h
    exact finish rel mo eq i (by grind only) (by grind only) (by grind only)

theorem natHit {a M : ℕ} (ha : 4 ≤ a) (h : Hit (a:ℤ) (M:ℤ)) :
    ∃ u v w : ℕ, M ≤ u ∧ u < v ∧ v ≤ 2*M ∧ u%3 = 1 ∧ a*u = 3*w*M+v := by
  obtain ⟨u,v,w,lo,mid,hi,mo,eq⟩ := h
  have hu : 0 ≤ u := by omega
  have hv : 0 ≤ v := by omega
  have hw : 0 ≤ w := by
    by_contra neg
    have ub := Int.mul_le_mul_of_nonneg_right (show 3*w ≤ 0 by omega) (Int.natCast_nonneg M)
    have lb := Int.mul_le_mul_of_nonneg_right (show 4 ≤ (a:ℤ) by omega) hu
    rw [Int.zero_mul] at ub
    omega
  refine ⟨u.toNat,v.toNat,w.toNat,by omega,by omega,by omega,by omega,?_⟩
  apply Int.ofNat_inj.mp
  simp only [Int.natCast_mul,Int.natCast_add,Int.toNat_of_nonneg hu,
    Int.toNat_of_nonneg hv,Int.toNat_of_nonneg hw]
  exact eq

end LatticeAux

open LatticeAux in
/-- Unbounded odd-height triangular congruence. The two graph-specific
    hypotheses cop and s2 are retained to match the caller's interface. -/
theorem lattice (a d : ℕ) (ha : 4 ≤ a) (hd : 5 ≤ d)
    (odd : d % 2 = 1) (cop : a.gcd d = 1)
    (s1 : a + 1 < d ∨ d + 1 < a)
    (s2 : 2*a + 1 < d ∨ d + 1 < 2*a)
    (s3 : d + 3 ≠ a) (s4 : a ≠ 2*d + 1) (large : 49 ≤ a + d) :
    ∃ u v w : ℕ, a+d ≤ u ∧ u < v ∧ v ≤ 2*(a+d) ∧ u % 3 = 1 ∧ a*u = 3*w*(a+d) + v := by
  have _graphDomain := And.intro cop s2
  let n := (a+d).sqrt
  have hn : 7 ≤ n := Nat.le_sqrt.mpr large
  have lo : n*n ≤ a+d := Nat.sqrt_le _
  have hi : a+d < (n+1)*(n+1) := Nat.lt_succ_sqrt _
  obtain ⟨p,b,q,hp,hp',rel,hq,hd',g⟩ := primitive a (a+d) n hn lo hi
  have sm : Short p b q := by
    rw [Int.natCast_add] at rel
    exact short (a:=a) (d:=d) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) hp rel
  have bound : (n:ℤ)*n ≤ ((a+d:ℕ):ℤ) := by rw [← Int.natCast_mul]; omega
  exact natHit ha (triangle (by omega) bound hp hp' rel hq hd' g sm)

end OddHeight
