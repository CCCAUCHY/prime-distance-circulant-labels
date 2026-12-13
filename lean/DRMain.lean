import DRSeeds
import CTTransfer

namespace DoubleRing
open ColumnTransfer

-- For a representative x < 2*h, pos h x is x modulo h.
def pos (h x : ℕ) := if x<h then x else x-h

def label (h : ℕ) (w : Layers) (x : ℕ) := w (x%2) (pos h x)

theorem pos_lt {h x : ℕ} (hx : x<2*h) : pos h x < h := by
  unfold pos
  split <;> omega

theorem pull_inj {t x y : ℕ} {w : Layers} (g : Ready (2*t+3) w)
    (hx : x<2*(2*t+3)) (hy : y<2*(2*t+3))
    (e : label (2*t+3) w x = label (2*t+3) w y) : x=y := by
  obtain ⟨parity,position⟩ := g.inj (x%2) _ (y%2) _
    (by omega) (pos_lt hx) (by omega) (pos_lt hy) e
  unfold pos at position
  split_ifs at position <;> omega

theorem pull_edge {t x y s : ℕ} {w : Layers} (g : Ready (2*t+3) w)
    (hx : x<2*(2*t+3)) (hy : y<2*(2*t+3))
    (hs : s=1 ∨ s=2*t) (e : Jump (2*(2*t+3)) x y s) :
    Edge (label (2*t+3) w y) (label (2*t+3) w x) := by
  unfold Jump at e
  unfold label
  rcases hs with a|a
  · have b : y%2=1-x%2 := by omega
    rw [b]
    apply flip
    apply g.across _ _ _ (by omega) (pos_lt hx) (pos_lt hy)
    unfold Jump pos
    split_ifs <;> omega
  · have b : y%2=x%2 := by omega
    rw [b]
    apply g.within _ _ _ (by omega) (pos_lt hy) (pos_lt hx)
    unfold Jump pos
    split_ifs <;> omega

theorem entrance23 (t : ℕ) (ht : 2 ≤ t) :
    let n := 2*(2*t+3)
    ∃ a : ZMod n → ℤ, Function.Injective a ∧
      ∀ x : ZMod n, ∀ s : ℕ, s=1 ∨ s=2*t →
        let d := (a (x+(s:ZMod n)) - a x).natAbs
        d.Prime ∧ d ≤ 23 := by
  let _ : NeZero (2*(2*t+3)) := ⟨by omega⟩
  obtain ⟨w,g⟩ := all_odd (2*t+3) (by omega) (by omega)
  refine ⟨fun x => (label (2*t+3) w x.val : ℤ),?_,?_⟩
  · intro x y e
    change (label (2*t+3) w x.val : ℤ) = (label (2*t+3) w y.val : ℤ) at e
    exact ZMod.val_injective _ (pull_inj g (ZMod.val_lt x) (ZMod.val_lt y) (by omega))
  · intro x s hs
    have e := mod_step x s (by omega)
    exact pull_edge g (ZMod.val_lt x) (ZMod.val_lt _) hs e

theorem entrance (t : ℕ) (ht : 2 ≤ t) : PD (2*(2*t+3)) (2*t) := by
  obtain ⟨a,inj,e⟩ := entrance23 t ht
  exact ⟨a,inj,fun x s hs => (e x s hs).1⟩

theorem even_columns (r t : ℕ) (hr : 2 ≤ r) (ev : Even r) (ht : 2 ≤ t) :
    PD ((2*t+3)*r) (t*r) := by
  have start : PD ((2*t+3)*2) (t*2) := by
    rw [Nat.mul_comm (2*t+3) 2, Nat.mul_comm t 2]
    exact entrance t ht
  obtain ⟨m,hm⟩ := ev
  rw [show r=2+2*(m-1) by omega]
  exact transfer (2*t+3) t 2 (m-1) (by omega) (by omega) (by decide) start

end DoubleRing

#print ColumnTransfer.PD
#check DoubleRing.entrance23
#check DoubleRing.entrance
#check DoubleRing.even_columns
#print axioms DoubleRing.pull_inj
#print axioms DoubleRing.pull_edge
#print axioms DoubleRing.entrance23
#print axioms DoubleRing.entrance
#print axioms DoubleRing.even_columns
