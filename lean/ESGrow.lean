import CTGrid
import ESIndex

namespace EvenSlope
open ColumnTransfer FourCharts

structure Ready (c n p : ℕ) (w : ℕ → ℕ) : Prop where
  size : 8 ≤ n
  pairs : c=2 → n%2=0
  inj : ∀ i j, i<n → j<n → w i=w j → i=j
  edges : ∀ i j, i<n → j<n → Edge c n i j → Good (w i) (w j)
  low : ∀ i, i<n → (i<4 ∨ n ≤ i+4) → w i<p
  left : ∀ i j, i<4 → j<4 → Forward c i (j+4) → Good (w i) (p+w j)
  right : ∀ i j, i<4 → j<4 → Forward c i (j+4) →
    Good (p+w (n-4+i)) (w (n-4+j))

def grow (n p : ℕ) (w : ℕ → ℕ) (i : ℕ) :=
  if i<4 then w i else if i<n+4 then p+w (i-4) else w (i-8)

-- A step of 5 starts only at an even index. Thus its endpoints at
-- a seam belong to the four positions on either side.
set_option maxHeartbeats 2500000 in
theorem extend {c n p : ℕ} {w : ℕ → ℕ} (h : Ready c n p w) :
    Ready c (n+8) p (grow n p w) := by
  have hn := h.size
  have ht := h.pairs
  constructor
  · omega
  · intro e; have := ht e; omega
  · intro i j hi hj e
    unfold grow at e
    split_ifs at e
    · exact h.inj i j (by omega) (by omega) e
    · have := h.low i (by omega) (by omega); omega
    · have := h.inj i (j-8) (by omega) (by omega) e; omega
    · have := h.low j (by omega) (by omega); omega
    · have := h.inj (i-4) (j-4) (by omega) (by omega) (Nat.add_left_cancel e); omega
    · have := h.low (j-8) (by omega) (by omega); omega
    · have := h.inj (i-8) j (by omega) (by omega) e; omega
    · have := h.low (i-8) (by omega) (by omega); omega
    · have := h.inj (i-8) (j-8) (by omega) (by omega) e; omega
  · intro i j hi hj e
    have mod2 : c≠2 ∨ n%2=0 := by by_cases a : c=2; exact Or.inr (ht a); exact Or.inl a
    unfold Edge Forward at e
    unfold grow
    split_ifs
    · exact h.edges _ _ (by omega) (by omega) (Or.inl (by unfold Forward; omega))
    · exact h.left i (j-4) (by omega) (by omega) (by unfold Forward; omega)
    · omega
    · omega
    · exact (h.edges (i-4) (j-4) (by omega) (by omega)
        (Or.inl (by unfold Forward; omega))).shift p
    · have k := h.right (i-n) (j-(n+4)) (by omega) (by omega) (by unfold Forward; omega)
      rw [show n-4+(i-n)=i-4 by omega,show n-4+(j-(n+4))=j-8 by omega] at k
      exact k
    · exact h.edges _ _ (by omega) (by omega) (Or.inr (by unfold Forward; omega))
    · omega
    · exact h.edges _ _ (by omega) (by omega) (Or.inl (by unfold Forward; omega))
  · intro i hi he
    unfold grow
    split_ifs
    · exact h.low i (by omega) (by omega)
    · omega
    · exact h.low _ (by omega) (by omega)
  · intro i j hi hj e
    unfold grow
    rw [ite_eq_left hi,ite_eq_left hj]
    exact h.left i j hi hj e
  · intro i j hi hj e
    unfold grow
    rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]
    rw [show n+8-4+i-8=n-4+i by omega,show n+8-4+j-8=n-4+j by omega]
    exact h.right i j hi hj e

structure Key (c n i j k l d L p : ℕ) (w : ℕ → ℕ) : Prop extends Ready c n p w where
  capacity : p ≤ 1000
  ceil : ∀ x, x<n → w x<L
  positions : i<n ∧ j<n ∧ k<n ∧ l<n
  first : w i=w j+d
  last : w k=w l+d

abbrev Has (c n i j k l d L : ℕ) := ∃ p w, Key c n i j k l d L p w

theorem center {n p i : ℕ} (w : ℕ → ℕ) (hi : i<n) :
    grow n p w (i+4) = p+w i := by
  unfold grow
  rw [ite_eq_right (by omega),ite_eq_left (by omega),show i+4-4=i by omega]

theorem bigger {c n i j k l d L : ℕ} (s : Has c n i j k l d L) :
    Has c (n+8) (i+4) (j+4) (k+4) (l+4) d (L+1000) := by
  obtain ⟨p,w,a⟩ := s
  obtain ⟨hi,hj,hk,hl⟩ := a.positions
  have hn := a.size
  have hp := a.capacity
  refine ⟨p,grow n p w,extend a.toReady,hp,?_,by omega,?_,?_⟩
  · intro x hx
    unfold grow
    split_ifs
    · have := a.ceil x (by omega); omega
    · have := a.ceil (x-4) (by omega); omega
    · have := a.ceil (x-8) (by omega); omega
  · rw [center w hi,center w hj,a.first,Nat.add_assoc]
  · rw [center w hk,center w hl,a.last,Nat.add_assoc]

theorem repeat_grow {c n i j k l d : ℕ} (s : Has c n i j k l d 1000) (b : ℕ) :
    Has c (n+8*b) (i+4*b) (j+4*b) (k+4*b) (l+4*b) d (1000+1000*b) := by
  induction b with
  | zero => exact s
  | succ b ih =>
    rw [show n+8*(b+1)=n+8*b+8 by omega,show i+4*(b+1)=i+4*b+4 by omega,
        show j+4*(b+1)=j+4*b+4 by omega,show k+4*(b+1)=k+4*b+4 by omega,
        show l+4*(b+1)=l+4*b+4 by omega,show 1000+1000*(b+1)=1000+1000*b+1000 by omega]
    exact bigger ih

def readWord (a : List ℕ) (i : ℕ) : ℕ := a[i]?.getD 0

abbrev Test (c n i j k l d p : ℕ) (w : ℕ → ℕ) :=
  8 ≤ n ∧ (c=2 → n%2=0) ∧ p ≤ 1000 ∧
  (∀ x : Fin n, w x<p) ∧
  (∀ x y : Fin n, (w x=w y → x.val=y.val) ∧ (Edge c n x y → Good (w x) (w y))) ∧
  (∀ x y : Fin 4, Forward c x (y.val+4) →
    Good (w x) (p+w y) ∧ Good (p+w (n-4+x.val)) (w (n-4+y.val))) ∧
  (i<n ∧ j<n ∧ k<n ∧ l<n) ∧ w i=w j+d ∧ w k=w l+d

theorem checked {c n i j k l d : ℕ} (p : ℕ) (a : List ℕ)
    (test : Test c n i j k l d p (readWord a)) : Has c n i j k l d 1000 := by
  obtain ⟨s,b,cap,lo,u,v,limits,f,g⟩ := test
  refine ⟨p,readWord a,?_,cap,fun x hx => lt_of_lt_of_le (lo ⟨x,hx⟩) cap,limits,f,g⟩
  exact ⟨s,b,fun x y hx hy => (u ⟨x,hx⟩ ⟨y,hy⟩).1,
    fun x y hx hy => (u ⟨x,hx⟩ ⟨y,hy⟩).2,fun x hx _ => lo ⟨x,hx⟩,
    fun x y hx hy e => (v ⟨x,hx⟩ ⟨y,hy⟩ e).1,
    fun x y hx hy e => (v ⟨x,hx⟩ ⟨y,hy⟩ e).2⟩

abbrev Cases (d : ℕ) :=
  Has 2 22 12 11 9 10 d 1000 ∧ Has 2 26 14 9 11 16 d 1000 ∧
  Has 3 21 12 11 8 9 d 1000 ∧ Has 3 25 14 13 10 11 d 1000 ∧
  Has 3 23 13 6 9 16 d 1000 ∧ Has 3 27 15 8 11 18 d 1000

end EvenSlope

#print axioms EvenSlope.extend
#print axioms EvenSlope.repeat_grow
#print axioms EvenSlope.checked
