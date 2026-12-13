import LSWTransport
import DVNoSix

namespace LSW18
open ColumnTransfer DivisiblePD.NoSix

namespace OddTwo
variable {u v w z r : ℤ}

abbrev Five (x y : ℤ) : Prop := x-y=5 ∨ x-y= -5

/-- The common prime neighbour of three consecutive even-spaced labels
    is five units from the middle one, in either orientation. -/
theorem centered {x y : ℤ} (a : E (x-2) y) (b : E x y) (c : E (x+2) y) :
    Five x y := by
  have ar := mod_three a
  have br := mod_three b
  have cr := mod_three c
  have al := a.two_le
  have bl := b.two_le
  have cl := c.two_le
  unfold Five
  rcases (show (x-y)%3=0 ∨ (x-y)%3=1 ∨ (x-y)%3=2 by omega) with h|h|h <;> omega

theorem fan (vw : E v w) (wr : E w r) (vz : E v z) (wz : E w z) (zr : E z r)
    (p : v%2=w%2) (q : w%2=r%2) (ne : v≠r) : Five w z := by
  have a := even_distance vw p
  have b := even_distance wr q
  have h : v=w-2 ∧ r=w+2 ∨ v=w+2 ∧ r=w-2 := by omega
  have rz := DivisiblePD.NoSix.reverse zr
  rcases h with ⟨hv,hr⟩|⟨hv,hr⟩ <;> subst v r
  · exact centered vz wz rz
  · exact centered rz wz vz

/-- If u and w are two apart and v is five away from u, then z
    cannot continue the monochromatic line across w. -/
theorem carry (uw : E u w) (vz : E v z) (wz : E w z) (ne : u≠z)
    (five : Five u v) (p : u%2=w%2) : w%2≠z%2 ∧ Five w z := by
  have a := even_distance uw p
  unfold Five at *
  have m := mod_three vz
  have l := vz.two_le
  have dif : w%2≠z%2 := by
    intro e
    have b := even_distance wz e
    omega
  have b := even_distance vz (by omega)
  have c := mod_three wz
  have d := wz.two_le
  exact ⟨dif,by omega⟩

def Mark (u v w : ℤ) : Prop := v%2=w%2 ∨ (Five u v ∧ u%2=w%2)

theorem advance (vw : E v w) (wz : E w z) (zr : E z r) (uw : E u w)
    (vz : E v z) (wr : E w r) (uz : u≠z) (vr : v≠r) (m : Mark u v w) :
    w%2≠z%2 ∧ Mark w z r := by
  rcases m with same|⟨five,p⟩
  · have diff : w%2≠z%2 := fun e => triangle vw vz wz same (same.trans e)
    refine ⟨diff,?_⟩
    by_cases q : z%2=r%2
    · exact .inl q
    have eq : w%2=r%2 := by omega
    exact .inr ⟨fan vw wr vz wz zr same eq vr,eq⟩
  · obtain ⟨diff,h⟩ := carry uw vz wz uz five p
    refine ⟨diff,?_⟩
    by_cases q : z%2=r%2
    · exact .inl q
    exact .inr ⟨h,by omega⟩

/-- A cyclic odd word has a repeated parity among neighbours. We start
    at index 1 to keep the predecessor a natural number. -/
theorem repeat_color {n : ℕ} (odd : n%2=1) (f : ℕ → ℤ)
    (per : ∀ i, f (i+n)=f i) : ∃ i, (f (i+1))%2=(f (i+2))%2 := by
  by_contra h
  have flip (i : ℕ) : (f (i+1))%2 ≠ (f (i+2))%2 := fun e => h ⟨i,e⟩
  have color (i : ℕ) : (f (i+1))%2=((f 1)%2 + (i:ℤ))%2 := by
    induction i with
    | zero => simp
    | succ j =>
      have d := flip j
      rw [Nat.cast_succ]
      change (f (j+2))%2=_
      omega
  have b := color n
  rw [Nat.add_comm n 1,per] at b
  omega

theorem impossible {n : ℕ} (odd : n%2=1) (f : ℕ → ℤ) (per : ∀ i, f (i+n)=f i)
    (one : ∀ i, E (f i) (f (i+1))) (two : ∀ i, E (f i) (f (i+2)))
    (sep : ∀ i, f i≠f (i+3)) : False := by
  let M := fun i : ℕ => Mark (f i) (f (i+1)) (f (i+2))
  have step (i : ℕ) (m : M i) : (f (i+2))%2 ≠ (f (i+3))%2 ∧ M (i+2) :=
    advance (one (i+1)) (one (i+2)) (one (i+3)) (two i) (two (i+1)) (two (i+2))
      (sep i) (sep (i+1)) m
  obtain ⟨i,e⟩ := repeat_color odd f per
  have reach (j : ℕ) : M (i+2*j) := by
    induction j with
    | zero =>
      rw [Nat.mul_zero,Nat.add_zero]
      exact .inl e
    | succ j ih =>
      rw [Nat.mul_succ,← Nat.add_assoc]
      exact (step _ ih).2
  have dis := (step _ (reach (n/2))).1
  rw [show i+2*(n/2)+2=i+1+n by omega,show i+2*(n/2)+3=i+2+n by omega,per,per] at dis
  exact dis e

end OddTwo

theorem odd_two (n : ℕ) (hn : 5≤n) (onum : n%2=1) : ¬PD n 2 := by
  rintro ⟨F,inj,go⟩
  let f := fun i : ℕ => F (i:ZMod n)
  have per (i : ℕ) : f (i+n)=f i := by
    simp only [f,Nat.cast_add,ZMod.natCast_self,add_zero]
  have edges (i s : ℕ) (hs : s=1 ∨ s=2) : E (f i) (f (i+s)) := by
    apply DivisiblePD.NoSix.reverse
    unfold f
    rw [Nat.cast_add]
    exact go _ s hs
  have sep (i : ℕ) : f i≠f (i+3) := by
    intro e
    have rel : i+0 ≡ i+3 [MOD n] :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mp (inj e)
    have t := (Nat.ModEq.add_left_cancel' i rel).eq_of_lt_of_lt (by omega) (by omega)
    omega
  exact OddTwo.impossible onum f per (fun i => edges i 1 (.inl rfl))
    (fun i => edges i 2 (.inr rfl)) sep

theorem half (n k : ℕ) (hk : 2≤k) (e : n=2*k+1) : ¬PD n k := by
  intro g
  apply odd_two n (by omega) (by omega)
  apply pull (b:=k) _ g
  right
  rw [show k*2+1=n by omega]
  exact (dvd_refl n).modEq_zero_nat

theorem necessary (n k : ℕ) (hk : 2≤k) (hn : 2*k≤n) (pd : PD n k) :
    ¬Excluded n k := by
  rintro (⟨onum,rfl⟩|⟨_,e⟩|bad)
  · exact odd_two n (by omega) onum pd
  · exact half n k hk e pd
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj bad
    exact DivisiblePD.NoSix.no_six pd

end LSW18
