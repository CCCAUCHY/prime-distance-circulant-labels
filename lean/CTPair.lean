import CTGrid

-- Positive paired-circle construction only. First expand pairs into
-- ordinary cyclic order, before any grouping into consecutive rows.
namespace PairCycle

abbrev Block := ℕ × ℕ
abbrev Good (d x y : ℕ) := (x-y+(y-x)).Prime ∧ x-y+(y-x) ≤ d
abbrev Link (d : ℕ) (p q : Block) := Good d p.1 q.1 ∧ Good d p.1 q.2 ∧
  Good d p.2 q.1 ∧ Good d p.2 q.2
abbrev Apart (p q : Block) :=
  p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2
abbrev Next (m i j : ℕ) := j=i+1 ∨ (i+1=m ∧ j=0)

structure OK (d m : ℕ) (g : ℕ → Block) : Prop where
  distinct : ∀ i, i<m → (g i).1 ≠ (g i).2
  apart : ∀ i j, i<j → j<m → Apart (g i) (g j)
  link : ∀ i j, i<m → j<m → Next m i j → Link d (g i) (g j)

def pos (m i : ℕ) := if i < m then i else i-m
def label (m : ℕ) (g : ℕ → Block) (i : ℕ) :=
  if i < m then (g i).1 else (g (i-m)).2

theorem pos_lt {i m : ℕ} (hi : i < 2*m) : pos m i < m := by
  unfold pos
  split <;> omega

theorem diff {d m i j : ℕ} {g : ℕ → Block} (h : OK d m g)
    (hj : j < 2*m) (lt : pos m i < pos m j) :
    label m g i ≠ label m g j := by
  have a := h.apart _ _ lt (pos_lt hj)
  unfold Apart pos at a
  unfold label
  split_ifs at a ⊢ <;> omega

theorem inj {d m i j : ℕ} {g : ℕ → Block} (h : OK d m g)
    (hi : i < 2*m) (hj : j < 2*m) (e : label m g i = label m g j) : i=j := by
  rcases lt_trichotomy (pos m i) (pos m j) with l|l|l
  · exact False.elim (diff h hj l e)
  · have a := h.distinct _ (pos_lt hi)
    unfold pos at a l
    unfold label at e
    split_ifs at a l e <;> first | omega |
      (rw [l] at a e; omega)
  · exact False.elim (diff h hi l e.symm)

theorem cross {d m i j : ℕ} {g : ℕ → Block} (h : OK d m g)
    (hi : i < 2*m) (hj : j < 2*m) (l : Next m (pos m i) (pos m j)) :
    Good d (label m g i) (label m g j) := by
  have a := h.link _ _ (pos_lt hi) (pos_lt hj) l
  unfold Link pos at a
  unfold label
  split_ifs at a ⊢ <;> first | exact a.1 | exact a.2.1 | exact a.2.2.1 | exact a.2.2.2

abbrev Step (k i j : ℕ) :=
  j=i+1 ∨ j=i+k ∨ j+(2*k+2)=i+1 ∨ j+(2*k+2)=i+k

theorem project {k i j : ℕ} (hi : i < 2*k+2) (hj : j < 2*k+2) (e : Step k i j) :
    Next (k+1) (pos (k+1) i) (pos (k+1) j) ∨
    Next (k+1) (pos (k+1) j) (pos (k+1) i) := by
  unfold Step at e
  unfold Next pos
  split_ifs <;> omega

theorem distance {d k i j : ℕ} {g : ℕ → Block}
    (h : OK d (k+1) g) (hi : i < 2*k+2) (hj : j < 2*k+2) (e : Step k i j) :
    Good d (label (k+1) g i) (label (k+1) g j) := by
  rcases project hi hj e with a|a
  · exact cross h (by omega) (by omega) a
  · unfold Good
    rw [add_comm]
    exact cross h (by omega) (by omega) a

def Y : Block := (2,17)
def A (j : ℕ) : Block := (7*j,7*j+4)
def B (t : ℕ) : Block := (7*t+18,7*t+24)
def C (t : ℕ) : Block := (7*t+21,7*t+29)
def F (t : ℕ) : Block := (7*t+26,7*t+32)
def D (j : ℕ) : Block := (7*j+15,7*j+19)

-- m = 2*t+7. At t=0 the descending part consists of D 0 alone.
def chain (t i : ℕ) : Block :=
  if i = 0 then Y
  else if i ≤ t+2 then A (i-1)
  else if i = t+3 then B t
  else if i = t+4 then C t
  else if i = t+5 then F t
  else D (2*t+6-i)

theorem chain_distinct (t i : ℕ) :
    (chain t i).1 ≠ (chain t i).2 := by
  unfold chain
  split_ifs <;> simp only [Y,A,B,C,F,D] <;> omega

set_option maxHeartbeats 2000000 in
theorem chain_apart (t i j : ℕ) (lt : i<j) (hj : j<2*t+7) :
    Apart (chain t i) (chain t j) := by
  unfold chain
  split_ifs <;> try omega
  all_goals (simp only [Apart,Y,A,B,C,F,D]; omega)

theorem allowed {x y : ℕ}
    (h : let z := x-y+(y-x)
         z=2 ∨ z=3 ∨ z=5 ∨ z=7 ∨ z=11 ∨ z=13 ∨ z=17) : Good 17 x y := by
  unfold Good
  generalize x-y+(y-x) = d at *
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

set_option maxHeartbeats 3000000 in
theorem chain_link (t i j : ℕ) (hi : i<2*t+7) (hj : j<2*t+7)
    (e : Next (2*t+7) i j) : Link 17 (chain t i) (chain t j) := by
  unfold Next at e
  unfold chain
  split_ifs <;> try omega
  all_goals
    simp only [Link,Y,A,B,C,F,D]
    refine ⟨allowed ?_,allowed ?_,allowed ?_,allowed ?_⟩ <;> omega

theorem chain_ok (t : ℕ) : OK 17 (2*t+7) (chain t) :=
  ⟨fun i _ => chain_distinct t i, chain_apart t, chain_link t⟩

def seed : ℕ → Block
  | 0 => (0,24)
  | 1 => (5,11)
  | 2 => (18,22)
  | 3 => (15,20)
  | _ => (13,17)

theorem seed_ok : OK 19 5 seed := by
  have a : ∀ i : Fin 5, (seed i).1 ≠ (seed i).2 := by decide +kernel
  have b : ∀ i j : Fin 5, i.val < j.val → Apart (seed i) (seed j) := by decide +kernel
  have c : ∀ i j : Fin 5, Next 5 i j → Link 19 (seed i) (seed j) := by decide +kernel
  exact ⟨fun i hi => a ⟨i,hi⟩,fun i j h hj => b ⟨i,by omega⟩ ⟨j,hj⟩ h,
    fun i j hi hj => c ⟨i,hi⟩ ⟨j,hj⟩⟩

def Bounded (k D : ℕ) : Prop :=
  let n := 2*k+2
  ∃ a : ZMod n → ℤ, Function.Injective a ∧
    ∀ i : ZMod n, ∀ s : ℕ, s = 1 ∨ s = k →
      let d := (a (i+(s:ZMod n)) - a i).natAbs
      d.Prime ∧ d ≤ D

theorem index_step (k : ℕ) (i : ZMod (2*k+2)) (s : ℕ)
    (hs : s = 1 ∨ s = k) : Step k i.val (i + (s : ZMod (2*k+2))).val := by
  let _ : NeZero (2*k+2) := ⟨by omega⟩
  have hi := ZMod.val_lt i
  rw [ZMod.val_add,ZMod.val_natCast,Nat.mod_eq_of_lt (show s < 2*k+2 by omega)]
  unfold Step
  by_cases h : i.val+s < 2*k+2
  · rw [Nat.mod_eq_of_lt h]; omega
  · rw [Nat.mod_eq_sub_mod (show 2*k+2 ≤ i.val+s by omega),
        Nat.mod_eq_of_lt (show i.val+s-(2*k+2) < 2*k+2 by omega)]
    omega

theorem of_ok {k d : ℕ} {g : ℕ → Block} (h : OK d (k+1) g) : Bounded k d := by
  let _ : NeZero (2*k+2) := ⟨by omega⟩
  let w := label (k+1) g
  refine ⟨fun i => (w i.val : ℤ),?_,?_⟩
  · intro i j e
    change (w i.val : ℤ) = (w j.val : ℤ) at e
    have hi := ZMod.val_lt i
    have hj := ZMod.val_lt j
    exact ZMod.val_injective _ (inj h (by omega) (by omega)
      (show w i.val = w j.val by omega))
  · intro i s hs
    let j := i + (s : ZMod (2*k+2))
    have e := distance h (ZMod.val_lt i) (ZMod.val_lt j) (index_step k i s hs)
    change Nat.Prime ((w j.val : ℤ)-w i.val).natAbs ∧ ((w j.val : ℤ)-w i.val).natAbs ≤ d
    rw [show ((w j.val:ℤ)-w i.val).natAbs =
        w i.val-w j.val+(w j.val-w i.val) by omega]
    exact e

theorem large_even (k : ℕ) (hk : 6 ≤ k) (he : Even k) : Bounded k 17 := by
  obtain ⟨r,hr⟩ := he
  apply of_ok (g:=chain (r-3))
  rw [show k+1=2*(r-3)+7 by omega]
  exact chain_ok _

theorem four : Bounded 4 19 := of_ok (k:=4) seed_ok

theorem Bounded.mono {k x y : ℕ} (h : Bounded k x) (le : x ≤ y) : Bounded k y := by
  obtain ⟨a,ha,e⟩ := h
  refine ⟨a,ha,fun i s hs => ?_⟩
  obtain ⟨p,b⟩ := e i s hs
  exact ⟨p,b.trans le⟩

theorem all_even (k : ℕ) (hk : 4 ≤ k) (he : Even k) : Bounded k 19 := by
  by_cases h4 : k=4
  · subst k; exact four
  · have h6 : 6 ≤ k := by obtain ⟨r,hr⟩ := he; omega
    exact (large_even k h6 he).mono (by decide)

end PairCycle

namespace ColumnTransfer

theorem two (t : ℕ) (ht : 2 ≤ t) : PD ((2*t+1)*2) (t*2) := by
  rw [show (2*t+1)*2 = 2*(t*2)+2 by omega]
  obtain ⟨a,h,e⟩ := PairCycle.all_even (t*2) (by omega) ⟨t,by omega⟩
  exact ⟨a,h,fun x s hs => (e x s hs).1⟩

end ColumnTransfer

#print axioms ColumnTransfer.two
