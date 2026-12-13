import CTGrid

namespace DivisiblePD.NoSix
open ColumnTransfer

-- E is on arbitrary integers, including negative values.
abbrev E (x y : ℤ) := Nat.Prime (x-y).natAbs

theorem reverse {x y : ℤ} (g : E x y) : E y x := by
  unfold E
  rw [show (y-x).natAbs=(x-y).natAbs by omega]
  exact g

theorem even_distance {x y : ℤ} (g : E x y) (e : x%2=y%2) :
    x=y-2 ∨ x=y+2 := by
  have d : (x-y).natAbs%2=0 := by omega
  have := (g.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero d)).resolve_left (by decide)
  omega

theorem mod_three {x y : ℤ} (g : E x y) :
    (x-y)%3=0 → x-y=3 ∨ x-y= -3 := by
  intro m
  have d : (x-y).natAbs%3=0 := by omega
  have := (g.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero d)).resolve_left (by decide)
  omega

-- Five required gaps in arithmetic progression. The middle one is
-- obtained from the shifted endpoints, not the opposite vertices.
theorem five {x y : ℤ}
    (a : E (x-2) (y+2)) (b : E (x-2) y) (c : E (x+2) (y+2))
    (d : E (x+2) y) (e : E (x+2) (y-2)) : False := by
  have ha := mod_three a
  have hb := mod_three b
  have hc := mod_three c
  have hd := mod_three d
  have he := mod_three e
  have small : -3 ≤ x-y ∧ x-y ≤ 3 := by
    have r : (x-y)%3=0 ∨ (x-y)%3=1 ∨ (x-y)%3=2 := by omega
    rcases r with r|r|r <;> omega
  have bl := b.two_le
  have dl := d.two_le
  omega

abbrev Pair := ℤ × ℤ
abbrev Has (A : Pair) (x : ℤ) := x=A.1 ∨ x=A.2
abbrev Link (A B : Pair) :=
  E A.1 B.1 ∧ E A.1 B.2 ∧ E A.2 B.1 ∧ E A.2 B.2

theorem reverse_link {A B : Pair} (g : Link A B) : Link B A :=
  ⟨reverse g.1, reverse g.2.2.1, reverse g.2.1, reverse g.2.2.2⟩

theorem between {A B : Pair} {x y : ℤ} (g : Link A B) (a : Has A x) (b : Has B y) :
    E x y := by
  rcases a with rfl|rfl <;> rcases b with rfl|rfl
  · exact g.1
  · exact g.2.1
  · exact g.2.2.1
  · exact g.2.2.2

theorem endpoints {A : Pair} {x : ℤ} (ne : A.1≠A.2)
    (g : E A.1 x) (h : E A.2 x) (a : A.1%2=x%2) (b : A.2%2=x%2) :
    Has A (x-2) ∧ Has A (x+2) := by
  have e := even_distance g a
  have f := even_distance h b
  unfold Has
  omega

-- Two monochromatic parts cannot have the same color.
theorem two_parts {A B : Pair} (l : Link A B) (na : A.1≠A.2) (nb : B.1≠B.2)
    (pa : A.1%2=A.2%2) (pb : B.1%2=B.2%2) : A.1%2≠B.1%2 := by
  intro p
  have a := even_distance l.1 p
  have b := even_distance l.2.1 (p.trans pb)
  have c := even_distance l.2.2.1 (pa.symm.trans p)
  have d := even_distance l.2.2.2 (pa.symm.trans (p.trans pb))
  omega

theorem triangle {a b x : ℤ} (g : E a b) (h : E a x) (i : E b x)
    (p : a%2=b%2) (q : a%2=x%2) : False := by
  have s := even_distance g p
  have t := even_distance h q
  have u := even_distance i (p.symm.trans q)
  omega

theorem opposite {a b : ℤ} {C : Pair} (mix : C.1%2≠C.2%2)
    (g : E a b) (h : E a C.1) (i : E a C.2) (j : E b C.1) (k : E b C.2) :
    a%2≠b%2 := by
  intro p
  by_cases q : a%2=C.1%2
  · exact triangle g h j p q
  · exact triangle g i k p (by omega)

theorem arranged {A B C : Pair} (na : A.1≠A.2) (nb : B.1≠B.2)
    (ab : Link A B) (ac : Link A C) (bc : Link B C)
    (pa : A.1%2=C.1%2) (qa : A.2%2=C.1%2)
    (pb : B.1%2=C.2%2) (qb : B.2%2=C.2%2) : False := by
  obtain ⟨al,ar⟩ := endpoints na ac.1 ac.2.2.1 pa qa
  obtain ⟨bl,br⟩ := endpoints nb bc.2.1 bc.2.2.2 pb qb
  have y : Has C C.2 := Or.inr rfl
  exact five (x:=C.1) (y:=C.2)
    (between ab al br) (between ac al y) (between ab ar br) (between ac ar y) (between ab ar bl)

theorem mixed {A B C : Pair} (na : A.1≠A.2) (nb : B.1≠B.2)
    (ab : Link A B) (ac : Link A C) (bc : Link B C) (mix : C.1%2≠C.2%2) : False := by
  have d₁ := opposite (C:=C) mix ab.1 ac.1 ac.2.1 bc.1 bc.2.1
  have d₂ := opposite (C:=C) mix ab.2.1 ac.1 ac.2.1 bc.2.2.1 bc.2.2.2
  have d₃ := opposite (C:=C) mix ab.2.2.1 ac.2.2.1 ac.2.2.2 bc.1 bc.2.1
  by_cases e : A.1%2=C.1%2
  · exact arranged na nb ab ac bc e (by omega) (by omega) (by omega)
  · exact arranged nb na (reverse_link ab) bc ac (by omega) (by omega) (by omega) (by omega)

-- A complete tripartite graph with three parts of size two.
theorem no_tripartite {A B C : Pair} (na : A.1≠A.2) (nb : B.1≠B.2) (nc : C.1≠C.2)
    (ab : Link A B) (ac : Link A C) (bc : Link B C) : False := by
  by_cases a : A.1%2=A.2%2
  · by_cases b : B.1%2=B.2%2
    · by_cases c : C.1%2=C.2%2
      · have d := two_parts ab na nb a b
        have e := two_parts ac na nc a c
        have f := two_parts bc nb nc b c
        omega
      · exact mixed na nb ab ac bc c
    · exact mixed na nc ac ab (reverse_link bc) b
  · exact mixed nb nc bc (reverse_link ab) (reverse_link ac) a

abbrev Adj (x y : ZMod 6) :=
  x+1=y ∨ x+2=y ∨ y+1=x ∨ y+2=x

theorem no_six : ¬PD 6 2 := by
  rintro ⟨a,inj,edge⟩
  have one (x : ZMod 6) : E (a (x+1)) (a x) := by
    simpa only [Nat.cast_one] using edge x 1 (Or.inl rfl)
  have two (x : ZMod 6) : E (a (x+2)) (a x) := by
    simpa using edge x 2 (Or.inr rfl)
  have fit (x y : ZMod 6) (e : Adj x y) : E (a x) (a y) := by
    rcases e with rfl|rfl|rfl|rfl
    · exact reverse (one x)
    · exact reverse (two x)
    · exact one y
    · exact two y
  refine no_tripartite (A:=(a 0,a 3)) (B:=(a 1,a 4)) (C:=(a 2,a 5))
    (inj.ne (by decide +kernel)) (inj.ne (by decide +kernel)) (inj.ne (by decide +kernel)) ?_ ?_ ?_
  all_goals
    exact ⟨fit _ _ (by decide +kernel),fit _ _ (by decide +kernel),
      fit _ _ (by decide +kernel),fit _ _ (by decide +kernel)⟩

end DivisiblePD.NoSix

#print axioms DivisiblePD.NoSix.five
#print axioms DivisiblePD.NoSix.no_tripartite
#print axioms DivisiblePD.NoSix.no_six
