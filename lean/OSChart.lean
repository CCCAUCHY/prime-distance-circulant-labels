import OSGrow
import OSHeight

namespace OddSlope
open ColumnTransfer ThreeSlopes

def rot (n a x : ℕ) := if x+a<n then x+a else x+a-n

theorem rot_spec {n a x : ℕ} (ha : a<n) (hx : x<n) :
    rot n a x<n ∧ (x+a=rot n a x ∨ x+a=rot n a x+n) := by
  unfold rot; split <;> omega

theorem rot_inj {n a x y : ℕ} (ha : a<n) (hx : x<n) (hy : y<n)
    (e : rot n a x=rot n a y) : x=y := by
  have := rot_spec ha hx
  have := rot_spec ha hy
  omega

theorem as_step {c n x y : ℕ} (e : Edge c n x y) :
    ∃ s, 1 ≤ s ∧ s ≤ 4 ∧ Forward c x (x+s) ∧ Lands n x y s := by
  rcases e with f|f
  · refine ⟨y-x,?_,?_,?_,?_⟩ <;> unfold Forward at f <;> try unfold Forward
    all_goals try unfold Lands
    all_goals omega
  · refine ⟨y+n-x,?_,?_,?_,?_⟩ <;> unfold Forward at f <;> try unfold Forward
    all_goals try unfold Lands
    all_goals omega

theorem rot_edge {c n a x y : ℕ} (hn : 6 ≤ n) (ha : a<n) (hx : x<n) (hy : y<n)
    (mod3 : c≠3 ∨ (a%3=0 ∧ n%3=0)) (e : Edge c n x y) :
    Edge c n (rot n a x) (rot n a y) := by
  obtain ⟨_,u⟩ := rot_spec ha hx
  obtain ⟨_,v⟩ := rot_spec ha hy
  have bound := (rot_spec ha hx).1
  have bound' := (rot_spec ha hy).1
  have z : c≠3 ∨ (rot n a x)%3=x%3 := by omega
  obtain ⟨s,hs,hl,f,j⟩ := as_step e
  have step : Lands n (rot n a x) (rot n a y) s := by unfold Lands at j ⊢; omega
  have r : Forward c (rot n a x) (rot n a x+s) := by
    clear u v mod3 step j
    unfold Forward at f ⊢
    omega
  rcases step with eq|eq
  · rw [eq] at r; exact Or.inl r
  · rw [eq] at r; exact Or.inr r

theorem rot_linked {c n a x y : ℕ} (hn : 6 ≤ n) (ha : a<n) (hx : x<n) (hy : y<n)
    (mod3 : c≠3 ∨ (a%3=0 ∧ n%3=0)) (e : Linked c n x y) :
    Linked c n (rot n a x) (rot n a y) :=
  e.elim (fun u => Or.inl (rot_edge hn ha hx hy mod3 u)) (fun u => Or.inr (rot_edge hn ha hy hx mod3 u))

theorem make_entry {c n i j k l d L m p : ℕ} (seed : Has c n i j k l d L)
    (hm : 2 ≤ m) (hn : 2*m ≤ n) (cap : L ≤ p) (hp : p.Prime) (hpd : (p+d).Prime)
    (f : ℕ → ℕ) (rg : ∀ {x}, x<n → f x<n)
    (inj : ∀ {x y}, x<n → y<n → f x=f y → x=y)
    (link : ∀ {x y}, x<n → y<n → Original n m x y → Linked c n (f x) (f y))
    (corners : f 0=i ∧ f (m-1)=j ∧ f (n-1)=k ∧ f (n-m)=l) :
    Entry n m := by
  obtain ⟨P,w,a⟩ := seed
  obtain ⟨r,s,t,u⟩ := corners
  refine ⟨p,fun x => w (f x),hm,hn,hp,?_,?_,?_,?_,?_⟩
  · intro x y hx hy e
    exact inj hx hy (a.inj _ _ (rg hx) (rg hy) e)
  · intro x y hx hy e
    rcases link hx hy e with g|g
    · exact a.edges _ _ (rg hx) (rg hy) g
    · exact (a.edges _ _ (rg hy) (rg hx) g).symm
  · intro x hx _
    exact lt_of_lt_of_le (a.ceil _ (rg hx)) cap
  · rw [s,r,a.first,show p+(w j+d)=p+d+w j by omega]
    exact climb hpd _
  · rw [t,u,a.last,show p+(w l+d)=p+d+w l by omega]
    exact (climb hpd _).symm

theorem endpointA {h x i j : ℕ} (hx : x<2*h) (hi : i<2*h) (hj : j<2*h)
    (e : 3*x+i=j ∨ 3*x+i=j+2*h ∨ 3*x+i=j+4*h ∨ 3*x+i=j+6*h) :
    rot (2*h) i (chartA h x)=j := by
  have u : Rep (2*h) (3*x) (chartA h x) := reduction (by omega)
  have v := rot_spec hi (rangeA hx)
  unfold Rep at u
  omega

theorem endpointB {h x i j : ℕ} (hx : x<3*h) (hi : i<3*h) (hj : j<3*h)
    (e : 3*x+x%3+i=j ∨ 3*x+x%3+i=j+3*h ∨ 3*x+x%3+i=j+6*h ∨ 3*x+x%3+i=j+9*h) :
    rot (3*h) i (chartB h x)=j := by
  have u := reduction hx
  have v := rot_spec hi (rangeB hx)
  unfold Rep at u
  unfold chartB at v ⊢
  omega

end OddSlope
#print axioms OddSlope.make_entry
