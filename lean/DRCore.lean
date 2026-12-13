import CTGrid

namespace DoubleRing
open ColumnTransfer

abbrev Edge (x y : ℕ) :=
  Nat.Prime ((x:ℤ)-y).natAbs ∧ ((x:ℤ)-y).natAbs ≤ 23

theorem shift {x y : ℕ} (e : Edge x y) : Edge (17+x) (17+y) := by
  unfold Edge
  rw [show ((↑(17+x):ℤ)-↑(17+y)).natAbs = ((x:ℤ)-y).natAbs by omega]
  exact e

theorem flip {x y : ℕ} (e : Edge x y) : Edge y x := by
  unfold Edge
  rw [show ((y:ℤ)-x).natAbs = ((x:ℤ)-y).natAbs by omega]
  exact e

theorem up (x : ℕ) : Edge x (17+x) := by
  unfold Edge
  rw [show ((x:ℤ)-↑(17+x)).natAbs = 17 by omega]
  decide

abbrev Layers := ℕ → ℕ → ℕ

-- b = 0,1 selects a layer, i is the circular position.
structure Ready (h : ℕ) (w : Layers) : Prop where
  size : 7 ≤ h
  inj : ∀ b i c j, b<2 → i<h → c<2 → j<h → w b i = w c j → b=c ∧ i=j
  across : ∀ b i j, b<2 → i<h → j<h → Jump h i j 1 → Edge (w b i) (w (1-b) j)
  within : ∀ b i j, b<2 → i<h → j<h → Jump h i j 3 → Edge (w b i) (w b j)
  low : ∀ b i, b<2 → i<h → (i<3 ∨ h ≤ i+3) → w b i < 17
  left : ∀ b, b<2 → Edge (w b 2) (17+w (1-b) 0)
  right : ∀ b, b<2 → Edge (17+w b (h-1)) (w (1-b) (h-3))

def grow (h : ℕ) (w : Layers) (b i : ℕ) : ℕ :=
  if i<3 then w b i else if i<h+3 then 17+w b (i-3) else w b (i-6)

theorem extend {h : ℕ} {w : Layers} (g : Ready h w) : Ready (h+6) (grow h w) := by
  have hn := g.size
  constructor
  · omega
  · intro b i c j hb hi hc hj e
    unfold grow at e
    split_ifs at e
    · exact g.inj _ _ _ _ hb (by omega) hc (by omega) e
    · have := g.low b i hb (by omega) (by omega); omega
    · have := g.inj _ _ _ _ hb (by omega) hc (by omega) e; omega
    · have := g.low c j hc (by omega) (by omega); omega
    · have := g.inj b (i-3) c (j-3) hb (by omega) hc (by omega) (by omega); omega
    · have := g.low c (j-6) hc (by omega) (by omega); omega
    · have := g.inj _ _ _ _ hb (by omega) hc (by omega) e; omega
    · have := g.low b (i-6) hb (by omega) (by omega); omega
    · have := g.inj _ _ _ _ hb (by omega) hc (by omega) e; omega
  · intro b i j hb hi hj e
    unfold Jump at e
    unfold grow
    split_ifs
    · exact g.across _ _ _ hb (by omega) (by omega) (by unfold Jump; omega)
    · rw [show i=2 by omega,show j-3=0 by omega]
      exact g.left b hb
    · omega
    · omega
    · exact shift (g.across _ _ _ hb (by omega) (by omega) (by unfold Jump; omega))
    · rw [show i-3=h-1 by omega,show j-6=h-3 by omega]
      exact g.right b hb
    · exact g.across _ _ _ hb (by omega) (by omega) (by unfold Jump; omega)
    · omega
    · exact g.across _ _ _ hb (by omega) (by omega) (by unfold Jump; omega)
  · intro b i j hb hi hj e
    unfold Jump at e
    unfold grow
    split_ifs
    · omega
    · rw [show j-3=i by omega]; exact up _
    · omega
    · omega
    · exact shift (g.within _ _ _ hb (by omega) (by omega) (by unfold Jump; omega))
    · rw [show i-3=j-6 by omega]; exact flip (up _)
    · exact g.within _ _ _ hb (by omega) (by omega) (by unfold Jump; omega)
    · omega
    · omega
  · intro b i hb hi e
    unfold grow
    split_ifs
    · exact g.low _ _ hb (by omega) (by omega)
    · omega
    · exact g.low _ _ hb (by omega) (by omega)
  · intro b hb
    exact g.left b hb
  · intro b hb
    unfold grow
    split_ifs <;> try omega
    rw [show h+6-1-6=h-1 by omega,show h+6-3-6=h-3 by omega]
    exact g.right b hb

end DoubleRing

#print axioms DoubleRing.extend
