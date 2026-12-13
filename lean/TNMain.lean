import TNSeeds
import DRMain

namespace ThreeNine
open ColumnTransfer

-- On [0,6t+9), double is multiplication by 2 modulo 6t+9.
def twice (t z : ℕ) :=
  if 2*z < 6*t+9 then 2*z else 2*z-(6*t+9)

theorem twice_lt {t z : ℕ} (hz : z<6*t+9) : twice t z<6*t+9 := by
  unfold twice
  split <;> omega

theorem twice_inj {t x y : ℕ} (e : twice t x = twice t y) : x=y := by
  unfold twice at e
  split_ifs at e <;> omega

theorem twist_one {t x y : ℕ} (hx : x<6*t+9) (hy : y<6*t+9)
    (s : x+1=y ∨ x+1=y+(6*t+9)) :
    Step (6*t+9) (twice t x) (twice t y) := by
  unfold Step twice
  split_ifs <;> omega

-- Reversing the endpoints turns the jump 3t into the jump +9.
theorem twist_long {t x y : ℕ} (hx : x<6*t+9) (hy : y<6*t+9)
    (s : x+3*t=y ∨ x+3*t=y+(6*t+9)) :
    Step (6*t+9) (twice t y) (twice t x) := by
  unfold Step twice
  split_ifs <;> omega

theorem pull_edge {t x y s : ℕ} {w : ℕ → ℕ} (g : Ready (6*t+9) w)
    (hx : x<6*t+9) (hy : y<6*t+9) (hs : s=1 ∨ s=3*t) (e : Jump (6*t+9) x y s) :
    Edge (w (twice t y)) (w (twice t x)) := by
  rcases hs with h|h <;> subst s
  · exact flip (g.edges _ _ (twice_lt hx) (twice_lt hy) (twist_one hx hy e))
  · exact g.edges _ _ (twice_lt hy) (twice_lt hx) (twist_long hx hy e)

theorem entrance103 (t : ℕ) (ht : 2 ≤ t) :
    let n := 6*t+9
    ∃ a : ZMod n → ℤ, Function.Injective a ∧
      ∀ x : ZMod n, ∀ s : ℕ, s=1 ∨ s=3*t →
        let d := (a (x+(s:ZMod n)) - a x).natAbs
        d.Prime ∧ d ≤ 103 := by
  let _ : NeZero (6*t+9) := ⟨by omega⟩
  obtain ⟨w,g⟩ := covered t ht
  refine ⟨fun x => (w (twice t x.val) : ℤ),?_,?_⟩
  · intro x y e
    change (w (twice t x.val):ℤ) = (w (twice t y.val):ℤ) at e
    have he := g.inj _ _ (twice_lt (ZMod.val_lt x)) (twice_lt (ZMod.val_lt y))
      (show w (twice t x.val) = w (twice t y.val) by omega)
    exact ZMod.val_injective _ (twice_inj he)
  · intro x s hs
    have e := mod_step x s (by omega)
    exact pull_edge g (ZMod.val_lt x) (ZMod.val_lt _) hs e

theorem entrance (t : ℕ) (ht : 2 ≤ t) : PD (6*t+9) (3*t) := by
  obtain ⟨a,inj,e⟩ := entrance103 t ht
  exact ⟨a,inj,fun x s hs => (e x s hs).1⟩

theorem odd_columns (r t : ℕ) (hr : 3 ≤ r) (odd : Odd r) (ht : 2 ≤ t) :
    PD ((2*t+3)*r) (t*r) := by
  have start : PD ((2*t+3)*3) (t*3) := by
    rw [show (2*t+3)*3=6*t+9 by omega, Nat.mul_comm t 3]
    exact entrance t ht
  obtain ⟨m,hm⟩ := odd
  rw [show r=3+2*(m-1) by omega]
  exact transfer (2*t+3) t 3 (m-1) (by omega) (by omega) (by decide) start

theorem family (r t : ℕ) (hr : 2 ≤ r) (ht : 2 ≤ t) :
    PD ((2*t+3)*r) (t*r) := by
  by_cases he : r%2=0
  · exact DoubleRing.even_columns r t hr ⟨r/2,by omega⟩ ht
  · exact odd_columns r t (by omega) ⟨r/2,by omega⟩ ht

end ThreeNine

#check ThreeNine.entrance103
#check ThreeNine.entrance
#check ThreeNine.odd_columns
#check ThreeNine.family
#print axioms ThreeNine.twice_inj
#print axioms ThreeNine.pull_edge
#print axioms ThreeNine.entrance103
#print axioms ThreeNine.entrance
#print axioms ThreeNine.odd_columns
#print axioms ThreeNine.family
