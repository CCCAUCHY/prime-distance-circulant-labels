import Proof.Statement

/-!
A boundary certificate for the length-four extension.  Arrays are functions on ℕ;
only entries with indices below their length are used.  All labels are in ℤ.
-/
namespace DistanceFour

abbrev Word := ℕ → ℤ
abbrev Gap (x y : ℤ) := Nat.Prime (y - x).natAbs

/-- Conditions involving only the two fixed, four-entry arms. -/
def Frame (a d : Word) : Prop :=
  (∀ k : Fin 4, 0 ≤ a k.val ∧ a k.val < 19 ∧ 0 ≤ d k.val ∧ d k.val < 19) ∧
  (∀ i j : Fin 4,
     (a i.val = a j.val → i.val = j.val) ∧
     (d i.val = d j.val → i.val = j.val) ∧
     a i.val ≠ d j.val) ∧
  (∀ k : Fin 3,
     Gap (a k.val) (a (k.val+1)) ∧ Gap (d k.val) (d (k.val+1))) ∧
  Gap (a 3) (a 0 + 19) ∧ Gap (d 3 + 19) (d 0) ∧
  Gap (d 3) (a 0) ∧ (∀ k : Fin 4, Gap (d k.val) (a k.val))

/-- Internal edges and end data.  Wrap-around edges are supplied by Frame. -/
def Fits (a d : Word) (n : ℕ) (w : Word) : Prop :=
  (∀ i : Fin n, 0 ≤ w i.val) ∧
  (∀ i j : Fin n, i.val < j.val → w i.val ≠ w j.val) ∧
  (∀ k : Fin 4, w k.val = a k.val ∧ w (n-4+k.val) = d k.val) ∧
  (∀ i : Fin n, i.val+1 < n → Gap (w i.val) (w (i.val+1))) ∧
  (∀ i : Fin n, i.val+4 < n → Gap (w i.val) (w (i.val+4)))

def wrap (a d : Word) (n : ℕ) (w : Word) : Word := fun i =>
  if i < 4 then a i else if i < n+4 then w (i-4) + 19 else d (i-(n+4))

private theorem left {a d w : Word} {n i : ℕ} (h : i < 4) :
    wrap a d n w i = a i := ite_eq_left h

private theorem middle {a d w : Word} {n i : ℕ} (h₁ : 4 ≤ i) (h₂ : i < n+4) :
    wrap a d n w i = w (i-4) + 19 := by
  unfold wrap
  rw [ite_eq_right (by omega), ite_eq_left h₂]

private theorem right {a d w : Word} {n i : ℕ} (h : n+4 ≤ i) :
    wrap a d n w i = d (i-(n+4)) := by
  unfold wrap
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]

private theorem translate {x y : ℤ} (h : Gap x y) : Gap (x+19) (y+19) := by
  unfold Gap
  rw [show y+19-(x+19) = y-x by omega]
  exact h

private theorem up (x : ℤ) : Gap x (x+19) := by
  unfold Gap
  rw [show x+19-x = 19 by omega]
  decide

private theorem down (x : ℤ) : Gap (x+19) x := by
  unfold Gap
  rw [show x-(x+19) = -19 by omega]
  decide

/-- Extending either side of a word preserves every required internal condition. -/
theorem extend {a d w : Word} {n : ℕ} (hn : 8 ≤ n) (f : Frame a d)
    (old : Fits a d n w) : Fits a d (n+8) (wrap a d n w) := by
  rcases f with ⟨small, unique, around, enter, leave, _, _⟩
  rcases old with ⟨nonneg, inj, ends, short, long⟩
  have middleBig (i : ℕ) (h : i < n) : 19 ≤ w i + 19 := by
    have hh : 0 ≤ w i := nonneg ⟨i,h⟩
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i
    by_cases h : i.val < 4
    · rw [left h]
      exact (small ⟨i.val,h⟩).1
    by_cases k : i.val < n+4
    · rw [middle (by omega) k]
      have hx := middleBig (i.val-4) (by omega)
      omega
    rw [right (by omega)]
    exact (small ⟨i.val-(n+4), by omega⟩).2.2.1
  · intro i j hij eq
    by_cases h : i.val < 4
    · rw [left h] at eq
      by_cases h' : j.val < 4
      · rw [left h'] at eq
        have hx : i.val = j.val := (unique ⟨i.val,h⟩ ⟨j.val,h'⟩).1 eq
        omega
      by_cases k : j.val < n+4
      · rw [middle (by omega) k] at eq
        have hl : a i.val < 19 := (small ⟨i.val,h⟩).2.1
        have hg := middleBig (j.val-4) (by omega)
        omega
      rw [right (by omega)] at eq
      exact (unique ⟨i.val,h⟩ ⟨j.val-(n+4),by omega⟩).2.2 eq
    by_cases k : i.val < n+4
    · rw [middle (by omega) k] at eq
      by_cases k' : j.val < n+4
      · rw [middle (by omega) k'] at eq
        have heq : w (i.val-4) = w (j.val-4) := by omega
        exact inj ⟨i.val-4, by omega⟩ ⟨j.val-4, by omega⟩ (by simp only; omega) heq
      rw [right (by omega)] at eq
      have hl : d (j.val-(n+4)) < 19 := (small ⟨j.val-(n+4), by omega⟩).2.2.2
      have hg := middleBig (i.val-4) (by omega)
      omega
    rw [right (by omega), right (by omega)] at eq
    have hx : i.val-(n+4) = j.val-(n+4) :=
      (unique ⟨i.val-(n+4),by omega⟩ ⟨j.val-(n+4),by omega⟩).2.1 eq
    omega
  · intro k
    refine ⟨left k.isLt, ?_⟩
    rw [right (by omega),show n+8-4+k.val-(n+4)=k.val by omega]
  · intro i hi
    by_cases h : i.val < 3
    · rw [left (by omega),left (by omega)]
      exact (around ⟨i.val,h⟩).1
    by_cases hx : i.val = 3
    · have h0 : w 0 = a 0 := (ends ⟨0,by decide⟩).1
      rw [hx,left (by decide),middle (by decide) (by omega)]
      change Gap (a 3) (w 0+19)
      rwa [h0]
    by_cases h' : i.val+1 < n+4
    · rw [middle (by omega) (by omega),middle (by omega) h',
          show i.val+1-4=i.val-4+1 by omega]
      exact translate (short ⟨i.val-4,by omega⟩ (by simp only; omega))
    by_cases hy : i.val = n+3
    · have hd : w (n-4+3) = d 3 := (ends ⟨3,by decide⟩).2
      rw [middle (by omega) (by omega),right (by omega),
          show i.val-4=n-4+3 by omega,hd,show i.val+1-(n+4)=0 by omega]
      exact leave
    rw [right (by omega),right (by omega),
        show i.val+1-(n+4)=i.val-(n+4)+1 by omega]
    exact (around ⟨i.val-(n+4),by omega⟩).2
  · intro i hi
    by_cases h : i.val < 4
    · have ha : w i.val = a i.val := (ends ⟨i.val,h⟩).1
      rw [left h,middle (by omega) (by omega),Nat.add_sub_cancel,ha]
      exact up _
    by_cases hx : i.val < n
    · rw [middle (by omega) (by omega),middle (by omega) (by omega),
          show i.val+4-4=i.val-4+4 by omega]
      exact translate (long ⟨i.val-4,by omega⟩ (by simp only; omega))
    have hd : w (n-4+(i.val-n)) = d (i.val-n) := (ends ⟨i.val-n,by omega⟩).2
    rw [middle (by omega) (by omega), right (by omega),
        show i.val-4=n-4+(i.val-n) by omega, hd,
        show i.val+4-(n+4)=i.val-n by omega]
    exact down _

/-- The last one or four positions wrap to the first one or four positions. -/
theorem close_cycle {a d w : Word} {n : ℕ} (hn : 8 ≤ n) (f : Frame a d)
    (hw : Fits a d n w) : Admits n := by
  rcases f with ⟨_,_,_,_,_,close1,close4⟩
  rcases hw with ⟨_,inj,ends,short,long⟩
  refine ⟨fun i => w i.val, ?_, ?_⟩
  · intro i j eq
    change w i.val = w j.val at eq
    rcases lt_trichotomy i.val j.val with h|h|h
    · exact (inj i j h eq).elim
    · exact Fin.ext h
    · exact (inj j i h eq.symm).elim
  · intro i s hs
    change Gap (w i.val) (w ((i.val+s) % n))
    rcases hs with rfl|rfl
    · by_cases h : i.val+1 < n
      · rw [Nat.mod_eq_of_lt h]
        exact short i h
      have h0 : w 0 = a 0 := (ends ⟨0,by decide⟩).1
      have hd : w (n-4+3) = d 3 := (ends ⟨3,by decide⟩).2
      rw [show i.val+1=n by omega,Nat.mod_self,h0,show i.val=n-4+3 by omega,hd]
      exact close1
    · by_cases h : i.val+4 < n
      · rw [Nat.mod_eq_of_lt h]
        exact long i h
      let k : Fin 4 := ⟨i.val+4-n,by omega⟩
      have heq : i.val=n-4+k.val := by simp only [k]; omega
      have hmod : (i.val+4)%n = k.val := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hmod,(ends k).1,heq,(ends k).2]
      exact close4 k

theorem from_seed {a d w : Word} {m : ℕ} (hm : 8 ≤ m) (f : Frame a d)
    (seed : Fits a d m w) (k : ℕ) : Admits (m+8*k) := by
  have family (j : ℕ) : ∃ v, Fits a d (m+8*j) v := by
    induction j with
    | zero => exact ⟨w,by simpa using seed⟩
    | succ j ih =>
      obtain ⟨v,hv⟩ := ih
      rw [show m+8*(j+1)=m+8*j+8 by omega]
      exact ⟨_,extend (by omega) f hv⟩
  obtain ⟨v,hv⟩ := family k
  exact close_cycle (by omega) f hv

end DistanceFour

