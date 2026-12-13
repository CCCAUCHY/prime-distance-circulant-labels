import CTGrid
import SLIndex

namespace OddSlope
open ColumnTransfer ThreeSlopes

structure Ready (c n p : ℕ) (w : ℕ → ℕ) : Prop where
  size : 6 ≤ n
  triples : c=3 → n%3=0
  inj : ∀ i j, i<n → j<n → w i=w j → i=j
  edges : ∀ i j, i<n → j<n → Edge c n i j → Good (w i) (w j)
  low : ∀ i, i<n → (i<3 ∨ n ≤ i+3) → w i<p
  left : ∀ i j, i<3 → j<3 → Forward c i (j+3) → Good (w i) (p+w j)
  right : ∀ i j, i<3 → j<3 → Forward c i (j+3) →
    Good (p+w (n-3+i)) (w (n-3+j))

def grow (n p : ℕ) (w : ℕ → ℕ) (i : ℕ) :=
  if i<3 then w i else if i<n+3 then p+w (i-3) else w (i-6)

-- A forward edge cannot skip the next triple. In particular an offset
-- 4 from the last layer of a triple is forbidden by its residue.
theorem extend {c n p : ℕ} {w : ℕ → ℕ} (h : Ready c n p w) :
    Ready c (n+6) p (grow n p w) := by
  have hn := h.size
  have ht := h.triples
  constructor
  · omega
  · intro e; have := ht e; omega
  · intro i j hi hj e
    unfold grow at e
    split_ifs at e
    · exact h.inj i j (by omega) (by omega) e
    · have := h.low i (by omega) (by omega); omega
    · have := h.inj i (j-6) (by omega) (by omega) e; omega
    · have := h.low j (by omega) (by omega); omega
    · have := h.inj (i-3) (j-3) (by omega) (by omega) (Nat.add_left_cancel e); omega
    · have := h.low (j-6) (by omega) (by omega); omega
    · have := h.inj (i-6) j (by omega) (by omega) e; omega
    · have := h.low (i-6) (by omega) (by omega); omega
    · have := h.inj (i-6) (j-6) (by omega) (by omega) e; omega
  · intro i j hi hj e
    have mod3 : c≠3 ∨ n%3=0 := by by_cases a : c=3; exact Or.inr (ht a); exact Or.inl a
    unfold Edge Forward at e
    unfold grow
    split_ifs
    · exact h.edges _ _ (by omega) (by omega) (Or.inl (by unfold Forward; omega))
    · exact h.left i (j-3) (by omega) (by omega) (by unfold Forward; omega)
    · omega
    · omega
    · exact (h.edges (i-3) (j-3) (by omega) (by omega)
        (Or.inl (by unfold Forward; omega))).shift p
    · have k := h.right (i-n) (j-(n+3)) (by omega) (by omega) (by unfold Forward; omega)
      rw [show n-3+(i-n)=i-3 by omega,show n-3+(j-(n+3))=j-6 by omega] at k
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
    rw [show n+6-3+i-6=n-3+i by omega,show n+6-3+j-6=n-3+j by omega]
    exact h.right i j hi hj e

structure Key (c n i j k l d L p : ℕ) (w : ℕ → ℕ) : Prop extends Ready c n p w where
  capacity : p ≤ 1000
  ceil : ∀ x, x<n → w x<L
  positions : i<n ∧ j<n ∧ k<n ∧ l<n
  first : w i=w j+d
  last : w k=w l+d

abbrev Has (c n i j k l d L : ℕ) := ∃ p w, Key c n i j k l d L p w

theorem center {n p i : ℕ} (w : ℕ → ℕ) (hi : i<n) :
    grow n p w (i+3) = p+w i := by
  unfold grow
  rw [ite_eq_right (by omega),ite_eq_left (by omega),show i+3-3=i by omega]

theorem bigger {c n i j k l d L : ℕ} (s : Has c n i j k l d L) :
    Has c (n+6) (i+3) (j+3) (k+3) (l+3) d (L+1000) := by
  obtain ⟨p,w,a⟩ := s
  obtain ⟨hi,hj,hk,hl⟩ := a.positions
  have hn := a.size
  have hp := a.capacity
  refine ⟨p,grow n p w,extend a.toReady,hp,?_,by omega,?_,?_⟩
  · intro x hx
    unfold grow
    split_ifs
    · have := a.ceil x (by omega); omega
    · have := a.ceil (x-3) (by omega); omega
    · have := a.ceil (x-6) (by omega); omega
  · rw [center w hi,center w hj,a.first,Nat.add_assoc]
  · rw [center w hk,center w hl,a.last,Nat.add_assoc]

theorem repeat_grow {c n i j k l d : ℕ} (s : Has c n i j k l d 1000) (b : ℕ) :
    Has c (n+6*b) (i+3*b) (j+3*b) (k+3*b) (l+3*b) d (1000+1000*b) := by
  induction b with
  | zero => exact s
  | succ b ih =>
    rw [show n+6*(b+1)=n+6*b+6 by omega,show i+3*(b+1)=i+3*b+3 by omega,
        show j+3*(b+1)=j+3*b+3 by omega,show k+3*(b+1)=k+3*b+3 by omega,
        show l+3*(b+1)=l+3*b+3 by omega,show 1000+1000*(b+1)=1000+1000*b+1000 by omega]
    exact bigger ih

def readWord (a : List ℕ) (i : ℕ) : ℕ := a[i]?.getD 0

abbrev Test (c n i j k l d p : ℕ) (w : ℕ → ℕ) :=
  6 ≤ n ∧ (c=3 → n%3=0) ∧ p ≤ 1000 ∧
  (∀ x : Fin n, w x<p) ∧
  (∀ x y : Fin n, (w x=w y → x.val=y.val) ∧ (Edge c n x y → Good (w x) (w y))) ∧
  (∀ x y : Fin 3, Forward c x (y.val+3) →
    Good (w x) (p+w y) ∧ Good (p+w (n-3+x.val)) (w (n-3+y.val))) ∧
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
  Has 3 21 9 11 8 6 d 1000 ∧ Has 3 24 9 11 8 6 d 1000 ∧
  Has 3 21 9 5 8 12 d 1000 ∧ Has 3 24 9 5 8 12 d 1000

end OddSlope

#print axioms OddSlope.repeat_grow
#print axioms OddSlope.checked
