import CTGrid

-- Only lengths 6t+3 are needed, starting from the 15-term seed.
namespace ColumnTransfer.Seed

def Edge (x y : ℕ) : Prop :=
  let d := ((x : ℤ) - (y : ℤ)).natAbs
  d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 7 ∨ d = 11 ∨ d = 13 ∨ d = 17

instance (x y : ℕ) : Decidable (Edge x y) := by unfold Edge; infer_instance

theorem ediff {x y : ℕ} (h : Edge x y) :
    Nat.Prime ((x : ℤ) - (y : ℤ)).natAbs ∧ ((x : ℤ) - (y : ℤ)).natAbs ≤ 17 := by
  unfold Edge at h
  generalize ((x : ℤ) - (y : ℤ)).natAbs = d at *
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem tr {x y : ℕ} (h : Edge x y) : Edge (x+13) (y+13) := by
  have : ((x+13 : ℕ) : ℤ) - ((y+13 : ℕ) : ℤ) = (x:ℤ) - y := by omega
  unfold Edge at *
  rw [this]
  exact h

theorem rise (x : ℕ) : Edge x (x+13) := by
  unfold Edge
  omega

theorem fall (x : ℕ) : Edge (x+13) x := by
  unfold Edge
  omega

abbrev Step (n i j : ℕ) :=
  j=i+2 ∨ j=i+3 ∨ j+n=i+2 ∨ j+n=i+3

structure OK (n : ℕ) (w : ℕ → ℕ) : Prop where
  inj : ∀ i j, i<n → j<n → w i = w j → i=j
  edges : ∀ i j, i<n → j<n → Step n i j → Edge (w i) (w j)

-- The two boundary predicates cover the step-2 edges between
-- the outside triples and the translated copy. Step 3 costs exactly 13.
structure Ready (n : ℕ) (w : ℕ → ℕ) : Prop extends OK n w where
  size : 11 ≤ n
  low : ∀ i, i<n → (i<3 ∨ n ≤ i+3) → w i < 13
  left : ∀ r, r<2 → Edge (w (r+1)) (w r+13)
  right : ∀ r, n ≤ r+3 → r+1<n → Edge (w (r+1)+13) (w r)

def grow (n : ℕ) (w : ℕ → ℕ) (i : ℕ) :=
  if i<3 then w i else if i<n+3 then w (i-3)+13 else w (i-6)

theorem extend {n : ℕ} {w : ℕ → ℕ} (h : Ready n w) : Ready (n+6) (grow n w) := by
  have hn := h.size
  constructor
  · constructor
    · intro i j hi hj e
      unfold grow at e
      split_ifs at e
      · exact h.inj i j (by omega) (by omega) e
      · have := h.low i (by omega) (by omega); omega
      · have := h.inj i (j-6) (by omega) (by omega) e; omega
      · have := h.low j (by omega) (by omega); omega
      · have := h.inj (i-3) (j-3) (by omega) (by omega) (by omega); omega
      · have := h.low (j-6) (by omega) (by omega); omega
      · have := h.inj (i-6) j (by omega) (by omega) e; omega
      · have := h.low (i-6) (by omega) (by omega); omega
      · have := h.inj (i-6) (j-6) (by omega) (by omega) e; omega
    · intro i j hi hj s
      unfold grow
      unfold Step at s
      split_ifs
      · exact h.edges _ _ (by omega) (by omega) (by unfold Step; omega)
      · rcases (show i=(j-3)+1 ∨ i=j-3 by omega) with e|e
        · rw [e]; exact h.left _ (by omega)
        · rw [e]; exact rise _
      · omega
      · omega
      · exact tr (h.edges _ _ (by omega) (by omega) (by unfold Step; omega))
      · rcases (show i-3=(j-6)+1 ∨ i-3=j-6 by omega) with e|e
        · rw [e]; exact h.right _ (by omega) (by omega)
        · rw [e]; exact fall _
      · exact h.edges _ _ (by omega) (by omega) (by unfold Step; omega)
      · omega
      · exact h.edges _ _ (by omega) (by omega) (by unfold Step; omega)
  · omega
  · intro i hi hev
    unfold grow
    split_ifs
    · exact h.low i (by omega) (by omega)
    · omega
    · exact h.low _ (by omega) (by omega)
  · intro r hr
    unfold grow
    split_ifs <;> first | omega | exact h.left _ hr
  · intro r h₁ h₂
    unfold grow
    split_ifs <;> try omega
    rw [show r+1-6=(r-6)+1 by omega]
    exact h.right _ (by omega) (by omega)


abbrev Test (n : ℕ) (w : ℕ → ℕ) : Prop :=
  ∀ i j : Fin n, (w i.val = w j.val → i.val=j.val) ∧
    (Step n i.val j.val → Edge (w i.val) (w j.val))

abbrev Strong (n : ℕ) (w : ℕ → ℕ) : Prop :=
  Test n w ∧ 11 ≤ n ∧ (∀ i : Fin n, i.val<3 ∨ n ≤ i.val+3 → w i.val < 13) ∧
    (∀ i : Fin 2, Edge (w (i.val+1)) (w i.val+13)) ∧
    (∀ i : Fin n, n ≤ i.val+3 → i.val+1 < n → Edge (w (i.val+1)+13) (w i.val))

theorem tested {n w} (h : Test n w) : OK n w :=
  ⟨fun i j hi hj => (h ⟨i,hi⟩ ⟨j,hj⟩).1,fun i j hi hj => (h ⟨i,hi⟩ ⟨j,hj⟩).2⟩

theorem checked {n w} (h : Strong n w) : Ready n w :=
  ⟨tested h.1,h.2.1,fun i hi => h.2.2.1 ⟨i,hi⟩,fun i hi => h.2.2.2.1 ⟨i,hi⟩,
    fun i h₁ h₂ => h.2.2.2.2 ⟨i,by omega⟩ h₁ h₂⟩

def read (l : List ℕ) (i : ℕ) := l[i]?.getD 0

def w15 := read [0,6,2,17,13,4,10,15,21,12,18,14,7,11,9]
theorem seed15 : Ready 15 w15 := by
  apply checked
  decide +kernel

-- Only length 15 is needed. Each increase of t raises the length by 6.
def bound (t : ℕ) := 21 + 13*(t-2)

theorem base (t : ℕ) (ht : 2 ≤ t) :
    ∃ w, Ready (6*t+3) w ∧ ∀ i, i<6*t+3 → w i ≤ bound t := by
  induction t, ht using Nat.le_induction with
  | base =>
    have small : ∀ i : Fin 15, w15 i ≤ bound 2 := by decide +kernel
    exact ⟨w15,seed15,fun i hi => small ⟨i,hi⟩⟩
  | succ t ht ih =>
    obtain ⟨w,hw,lo⟩ := ih
    rw [show 6*(t+1)+3 = 6*t+3+6 by omega]
    refine ⟨_,extend hw,?_⟩
    intro i hi
    unfold grow
    unfold bound at lo ⊢
    split_ifs
    · have := lo i (by omega); omega
    · have := lo (i-3) (by omega); omega
    · have := lo (i-6) (by omega); omega

-- On [0,6t+3), double is multiplication by 2 modulo 6t+3.
def twice (t z : ℕ) :=
  if 2*z < 6*t+3 then 2*z else 2*z-(6*t+3)

theorem twice_lt {t z : ℕ} (hz : z<6*t+3) : twice t z<6*t+3 := by
  unfold twice
  split <;> omega

theorem twice_inj {t x y : ℕ} (e : twice t x = twice t y) : x=y := by
  unfold twice at e
  split_ifs at e <;> omega

theorem twist_one {t x y : ℕ} (hx : x<6*t+3) (hy : y<6*t+3)
    (s : x+1=y ∨ x+1=y+(6*t+3)) :
    Step (6*t+3) (twice t x) (twice t y) := by
  unfold Step twice
  split_ifs <;> omega

-- Reversing the endpoints turns the jump 3t into the jump +3.
theorem twist_long {t x y : ℕ} (hx : x<6*t+3) (hy : y<6*t+3)
    (s : x+3*t=y ∨ x+3*t=y+(6*t+3)) :
    Step (6*t+3) (twice t y) (twice t x) := by
  unfold Step twice
  split_ifs <;> omega

end ColumnTransfer.Seed

namespace ColumnTransfer

open Seed

def entry (w : ℕ → ℕ) (t j i : ℕ) := w (twice t (3*j+i))

theorem entry_grid {t : ℕ} {w : ℕ → ℕ} (hw : Ready (6*t+3) w) :
    Grid (2*t+1) 3 t (entry w t) := by
  constructor
  · intro j i z v hj hi hz hv e
    unfold entry at e
    have h := hw.inj _ _ (twice_lt (by omega)) (twice_lt (by omega)) e
    have := twice_inj h
    omega
  · intro j i hj hi
    unfold entry
    exact (ediff (hw.edges _ _ (twice_lt (by omega)) (twice_lt (by omega))
      (twist_one (by omega) (by omega) (by omega)))).1
  · intro j z hj hz e
    unfold entry
    exact (ediff (hw.edges _ _ (twice_lt (by omega)) (twice_lt (by omega))
      (twist_one (by omega) (by omega) (by omega)))).1
  · intro j i z hj hi hz e
    unfold entry
    apply Good.symm
    exact (ediff (hw.edges _ _ (twice_lt (by omega)) (twice_lt (by omega))
      (twist_long (by omega) (by omega) (by omega)))).1

theorem three_grid (t : ℕ) (ht : 2 ≤ t) :
    ∃ f, Grid (2*t+1) 3 t f ∧ ∀ j i, j<2*t+1 → i<3 → f j i ≤ bound t := by
  obtain ⟨w,h,b⟩ := base t ht
  exact ⟨entry w t,entry_grid h,fun j i hj hi => b _ (twice_lt (by omega))⟩

theorem three (t : ℕ) (ht : 2 ≤ t) : PD ((2*t+1)*3) (t*3) := by
  obtain ⟨f,g,_⟩ := three_grid t ht
  exact of_grid (by omega) (by omega) (by omega) g

end ColumnTransfer

#print axioms ColumnTransfer.three
