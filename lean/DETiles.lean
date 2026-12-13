import DERed
namespace DoubleEven

def SmallPrime (z : Int) : Prop :=
  z=2 ∨ z=3 ∨ z=5 ∨ z=7 ∨ z=11 ∨ z=13 ∨ z=17

def Safe (x y z u v r : Int) : Prop :=
   (z=r → x=u ∧ y=v) ∧
   (ab (u-x)+ab (v-y)=1 → SmallPrime (ab (r-z)) ∧
     ((r-z)%2=0 → r-z = 2*((u-x)-(v-y))))

def sqMinus (x y : Int) :=
  if y= -1 then (if x= -2 then (0:Int) else if x= -1 then 2 else 13)
  else if y=0 then (if x= -2 then (7:Int) else if x= -1 then 9 else 11)
  else (if x= -2 then (5:Int) else if x= -1 then 16 else 18)

def sqPlus (i j x y : Int) :=
  if y= -2 then (if x= -2 then (9:Int) else if x= -1 then 11 else j)
  else if y= -1 then (if x= -2 then (7:Int) else if x= -1 then 0 else 17)
  else (if x= -2 then i else if x= -1 then 13 else 15)

def pick (x : Int) := if x%3=0 then (-3:Int) else if x%3=1 then 7 else 11

def sqLo (p x y : Int) := if x=0 then (if y=0 then (5:Int) else 7)
    else if y=0 then 3 else p+3
def sqHi (q x y : Int) := if x= -1 then (if y=0 then (9:Int) else 7)
    else if y=0 then 11 else 11-q

theorem pick_ok (x : Int) : (pick x= -3 ∨ pick x=7 ∨ pick x=11) ∧ pick x%3=x%3 := by
  unfold pick;omega

instance (z : Int) : Decidable (SmallPrime z) := by unfold SmallPrime;infer_instance
instance (x y z u v r : Int) : Decidable (Safe x y z u v r) := by unfold Safe;infer_instance

def Checked (t : Int → Int → Int) (lo : Int) :=
  ∀ l m : Fin 9,
    let x := (l.val:Int)%3-2
    let y := (l.val:Int)/3+lo
    let u := (m.val:Int)%3-2
    let v := (m.val:Int)/3+lo
    0 ≤ t x y ∧ t x y ≤ 18 ∧ Safe x y (t x y) u v (t u v)

instance (t : Int → Int → Int) (lo : Int) : Decidable (Checked t lo) := by
  unfold Checked;infer_instance

set_option maxRecDepth 8000
set_option maxHeartbeats 1200000

theorem checkMinus : Checked sqMinus (-1) := by decide +kernel
theorem checkPlusA : Checked (sqPlus 2 4) (-2) := by decide +kernel
theorem checkPlusB : Checked (sqPlus 2 6) (-2) := by decide +kernel
theorem checkPlusC : Checked (sqPlus 18 4) (-2) := by decide +kernel
theorem checkPlusD : Checked (sqPlus 18 6) (-2) := by decide +kernel

theorem checked_ok {t : Int → Int → Int} {lo : Int} (h : Checked t lo)
    {x y u v : Int} (s : -2 ≤ x ∧ x ≤ 0 ∧ lo ≤ y ∧ y ≤ lo+2)
    (r : -2 ≤ u ∧ u ≤ 0 ∧ lo ≤ v ∧ v ≤ lo+2) :
    0 ≤ t x y ∧ t x y ≤ 18 ∧ Safe x y (t x y) u v (t u v) := by
  let l : Fin 9 := ⟨(x+2+3*(y-lo)).toNat,by omega⟩
  let m : Fin 9 := ⟨(u+2+3*(v-lo)).toNat,by omega⟩
  have hp := h l m
  dsimp only [l,m] at hp
  rw [show ((↑(x+2+3*(y-lo)).toNat:Int)%3-2=x) by omega,
      show ((↑(x+2+3*(y-lo)).toNat:Int)/3+lo=y) by omega,
      show ((↑(u+2+3*(v-lo)).toNat:Int)%3-2=u) by omega,
      show ((↑(u+2+3*(v-lo)).toNat:Int)/3+lo=v) by omega] at hp
  exact hp

def CheckSmall (t : Int → Int → Int) (i : Int) :=
  ∀ l m : Fin 4,
    let x := (l.val:Int)%2-1
    let y := (l.val:Int)/2+i
    let u := (m.val:Int)%2-1
    let v := (m.val:Int)/2+i
    0 ≤ t x y ∧ t x y ≤ 14 ∧ Safe x y (t x y) u v (t u v)

instance (t : Int → Int → Int) (i : Int) : Decidable (CheckSmall t i) := by
  unfold CheckSmall;infer_instance

theorem lowCheck (x : Int) : CheckSmall (sqLo (pick x)) (-1) := by
  rcases (pick_ok x).1 with h|h|h <;> rw [h] <;> decide +kernel
theorem highCheck (x : Int) : CheckSmall (sqHi (pick x)) 0 := by
  rcases (pick_ok x).1 with h|h|h <;> rw [h] <;> decide +kernel

theorem checks {t : Int → Int → Int} {lo : Int} (h : CheckSmall t lo)
    {x y u v : Int} (s : -1 ≤ x ∧ x ≤ 0 ∧ lo ≤ y ∧ y ≤ lo+1)
    (r : -1 ≤ u ∧ u ≤ 0 ∧ lo ≤ v ∧ v ≤ lo+1) :
    0 ≤ t x y ∧ t x y ≤ 14 ∧ Safe x y (t x y) u v (t u v) := by
  let l : Fin 4 := ⟨(x+1+2*(y-lo)).toNat,by omega⟩
  let m : Fin 4 := ⟨(u+1+2*(v-lo)).toNat,by omega⟩
  have hp := h l m
  dsimp only [l,m] at hp
  rw [show ((↑(x+1+2*(y-lo)).toNat:Int)%2-1=x) by omega,
      show ((↑(x+1+2*(y-lo)).toNat:Int)/2+lo=y) by omega,
      show ((↑(u+1+2*(v-lo)).toNat:Int)%2-1=u) by omega,
      show ((↑(u+1+2*(v-lo)).toNat:Int)/2+lo=v) by omega] at hp
  exact hp

theorem safe_shift {x y z u v r : Int} (dy : Int) (h : Safe x (y-dy) z u (v-dy) r) :
    Safe x y z u v r := by
  unfold Safe at *
  rw [show v-dy-(y-dy)=v-y by omega] at h
  exact ⟨fun e => ⟨(h.1 e).1,by have := (h.1 e).2;omega⟩,h.2⟩

namespace Frame
variable (f : Frame) {n a : Int}

def shapeLow (J : Int → Int → Int) := pick (J (-1) (-1)-J (-1) 0)
def shapeHigh (J : Int → Int → Int) := pick (J 0 f.H-J 0 f.C)
def highI (J : Int → Int → Int) : Int := if J (-2) 0=0 then 18 else 2
def highJ (J : Int → Int → Int) : Int := if J 0 (-2)=0 then 6 else 4

def off (J : Int → Int → Int) (b x y : Int) :=
  if b=0 then
    if 5 ≤ f.w then sqLo (shapeLow J) x y
    else if f.e=1 then sqPlus (highI J) (highJ J) x y else sqMinus x y
  else if b=1 then sqHi (f.shapeHigh J) x (y-f.H)
  else if b < 2+f.H then 10+2*x
  else if b < f.start then 8-2*y
  else 9

def Range (b z : Int) : Prop :=
  0 ≤ z ∧ z ≤ 18 ∧ (5 ≤ f.w → z ≤ 14) ∧ (f.w=1 → 1 ≤ b → 8 ≤ z ∧ z ≤ 10)

theorem tile_check (c : Chart n a f) (J : Int → Int → Int)
    {d x y u v : Int} (s : f.Member n d x y) (t : f.Member n d u v) :
    f.Range d (f.off J d x y) ∧ Safe x y (f.off J d x y) u v (f.off J d u v) := by
  have hh := c.valid.1.h2;have hl := c.valid.1.l2
  rcases f.mem_pair c s t with ⟨p,q⟩|⟨hd,rfl,rfl⟩
  · unfold Seat at p q
    rcases p with h|h|h|h
    · have hw := h.1
      rcases h.2.2.2 with ⟨rfl,a1,a2⟩|⟨rfl,a1,a2⟩
      · simp only [off,ite_eq_left hw]
        obtain ⟨a3,a4,a5⟩ := checks (lowCheck (J (-1) (-1)-J (-1) 0))
          (x:=x) (y:=y) (u:=u) (v:=v) (by omega) (by omega)
        refine ⟨?_,a5⟩
        unfold Range shapeLow;omega
      · have hd : (1:Int)≠0 := by decide
        simp only [off,ite_eq_right hd]
        obtain ⟨a3,a4,a5⟩ := checks (highCheck (J 0 f.H-J 0 f.C))
          (x:=x) (y:=y-f.H) (u:=u) (v:=v-f.H) (by omega) (by omega)
        refine ⟨?_,safe_shift f.H a5⟩
        unfold Range shapeHigh;omega
    · obtain ⟨hw,rfl,_,_,rest⟩ := h
      have h5 : ¬5 ≤ f.w := by omega
      simp only [off, ite_eq_right h5]
      rcases rest with ⟨he,_,_⟩|⟨he,_,_⟩
      · rw [ite_eq_left he, ite_eq_left he]
        have ch : Checked (sqPlus (highI J) (highJ J)) (-2) := by
          unfold highI highJ
          split <;> split <;> first | exact checkPlusA | exact checkPlusB | exact checkPlusC | exact checkPlusD
        obtain ⟨a3,a4,a5⟩ := checked_ok ch (x:=x) (y:=y) (u:=u) (v:=v) (by omega) (by omega)
        exact ⟨by unfold Range;omega,a5⟩
      · have ne : f.e ≠ 1 := by omega
        rw [ite_eq_right ne,ite_eq_right ne]
        obtain ⟨a3,a4,a5⟩ := checked_ok checkMinus (x:=x) (y:=y) (u:=u) (v:=v)
          (by omega) (by omega)
        exact ⟨by unfold Range;omega,a5⟩
    · have ht : u ≥ -1 ∧ u ≤ 0 ∧ y=v := by omega
      have d0 : d≠0 := by omega
      have d1 : d≠1 := by omega
      have d2 : d<2+f.H := by omega
      simp only [off,ite_eq_right d0,ite_eq_right d1,ite_eq_left d2]
      refine ⟨by unfold Range;omega,?_,?_⟩
      · omega
      · intro near
        unfold ab at *
        exact ⟨Or.inl (by omega),by omega⟩
    · have ht : v ≥ -1 ∧ v ≤ 0 ∧ x=u := by omega
      have d0 : d≠0 := by omega
      have d1 : d≠1 := by omega
      have d2 : ¬d<2+f.H := by omega
      have d3 : d<f.start := by unfold start;omega
      simp only [off,ite_eq_right d0,ite_eq_right d1,ite_eq_right d2,ite_eq_left d3]
      refine ⟨by unfold Range;omega,?_,?_⟩
      · omega
      · intro near
        unfold ab at *
        exact ⟨Or.inl (by omega),by omega⟩
  · have h0 : d≠0 := by unfold start at *;omega
    have h1 : d≠1 := by unfold start at *;omega
    have h2 : ¬d<2+f.H := by unfold start at *;omega
    have h3 : ¬d<f.start := by omega
    simp only [off,ite_eq_right h0,ite_eq_right h1,ite_eq_right h2,ite_eq_right h3]
    refine ⟨by unfold Range;omega,fun _ => ⟨rfl,rfl⟩,?_⟩
    intro near
    unfold ab at near
    omega

end Frame
end DoubleEven
