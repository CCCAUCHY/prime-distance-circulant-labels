import DVPositive

namespace OddHeight.Strip
open ColumnTransfer

structure Rule where
  width : ℕ
  twist : ℕ
  s : ℕ
  i : ℕ
  t : ℕ
  j : ℕ

abbrev Arc (r : Rule) (s c : ℕ) :=
  (s=r.s ∧ c=r.i) ∨ (s=r.t ∧ c=r.j)

abbrev Word := ℕ → ℕ → ℕ

def Move (r : Rule) (H s c x b y d : ℕ) : Prop :=
  (x+s=y ∧ d=(b+c)%r.width) ∨
  (x+s=y+H ∧ d=(b+c+r.twist)%r.width)

def Valid (r : Rule) (H : ℕ) (f : Word) : Prop :=
  ∀ x b y d s c, x<H → b<r.width → y<H → d<r.width →
    Arc r s c → Move r H s c x b y d → Good (f x b) (f y d)

def Unique (r : Rule) (H : ℕ) (f : Word) : Prop :=
  ∀ x b y d, x<H → b<r.width → y<H → d<r.width →
    f x b=f y d → x=y ∧ b=d

structure OK (r : Rule) (H : ℕ) (f : Word) : Prop where
  inj : Unique r H f
  edges : Valid r H f

def grow (H K P : ℕ) (f : Word) (x b : ℕ) :=
  if x<K then f x b else if x<H+K then P+f (x-K) b else f (x-2*K) b

def Small (r : Rule) (H K P : ℕ) (f : Word) : Prop :=
  ∀ x b, x<H → b<r.width → (x<K ∨ H≤x+K) → f x b < P

structure Ready (r : Rule) (H K P : ℕ) (f : Word) : Prop extends OK r H f where
  size : 2*K<H
  steps : r.s≤K ∧ r.t≤K
  low : Small r H K P f
  next : Valid r (H+2*K) (grow H K P f)

variable {r : Rule} {H K P x y b d : ℕ} {f : Word}

lemma grow_unique (a : Unique r H f) (size : 2*K<H) (lo : Small r H K P f) :
    Unique r (H+2*K) (grow H K P f) := by
  intro x b y d hx hb hy hd eq
  unfold grow at eq
  split_ifs at eq
  · exact a _ _ _ _ (by omega) hb (by omega) hd eq
  · have := lo x b (by omega) hb (by omega); omega
  · have := a x b (y-2*K) d (by omega) hb (by omega) hd eq; omega
  · have := lo y d (by omega) hd (by omega); omega
  · have := a (x-K) b (y-K) d (by omega) hb (by omega) hd (by omega); omega
  · have := lo (y-2*K) d (by omega) hd (by omega); omega
  · have := a (x-2*K) b y d (by omega) hb (by omega) hd eq; omega
  · have := lo (x-2*K) b (by omega) hb (by omega); omega
  · have := a (x-2*K) b (y-2*K) d (by omega) hb (by omega) hd eq; omega

lemma grow_small (size : 2*K<H) (lo : Small r H K P f) :
    Small r (H+2*K) K P (grow H K P f) := by
  intro x b hx hb zone
  unfold grow
  split_ifs
  · exact lo _ _ (by omega) hb (by omega)
  · omega
  · exact lo _ _ (by omega) hb (by omega)

lemma front (size : 2*K<H) (hx : x<2*K) :
    grow (H+2*K) K P (grow H K P f) x b = grow H K P f x b := by
  unfold grow
  split_ifs <;> first | rfl | omega

lemma back (size : 2*K<H) (hx : H+2*K≤x) :
    grow (H+2*K) K P (grow H K P f) x b = grow H K P f (x-2*K) b := by
  unfold grow
  split_ifs <;> first | rfl | omega | (simp only [Nat.sub_sub]; congr 3; omega)

lemma middle (f : Word) (P b : ℕ) (lo : K≤x) (hi : x<H+K) :
    grow H K P f x b=P+f (x-K) b := by
  simp only [grow,ite_eq_right (Nat.not_lt.mpr lo),ite_eq_left hi]

lemma repeated (size : 2*K<H) (steps : r.s≤K ∧ r.t≤K)
    (v : Valid r (H+2*K) (grow H K P f)) :
    Valid r (H+2*K+2*K) (grow (H+2*K) K P (grow H K P f)) := by
  intro x b y d s c hx hb hy hd e move
  have hs : s≤K := by unfold Arc at e; omega
  rcases move with ⟨non,layer⟩|⟨wrap,layer⟩
  · by_cases small : x<K
    · rw [front size (show x<2*K by omega),front size (show y<2*K by omega)]
      exact v _ _ _ _ _ _ (by omega) hb (by omega) hd e (.inl ⟨non,layer⟩)
    by_cases big : H+3*K≤y
    · rw [back size (show H+2*K≤x by omega),back size (show H+2*K≤y by omega)]
      exact v _ _ _ _ _ _ (by omega) hb (by omega) hd e (.inl ⟨by omega,layer⟩)
    rw [middle _ _ b (show K≤x by omega) (show x<H+2*K+K by omega),
        middle _ _ d (show K≤y by omega) (show y<H+2*K+K by omega)]
    exact (v _ _ _ _ _ _ (by omega) hb (by omega) hd e (.inl ⟨by omega,layer⟩)).shift P
  · rw [back size (show H+2*K≤x by omega),front size (show y<2*K by omega)]
    exact v _ _ _ _ _ _ (by omega) hb (by omega) hd e (.inr ⟨by omega,layer⟩)

theorem again (a : Ready r H K P f) :
    Ready r (H+2*K) K P (grow H K P f) :=
  ⟨⟨grow_unique a.inj a.size a.low,a.next⟩,by have := a.size; omega,a.steps,
    grow_small a.size a.low,repeated a.size a.steps a.next⟩

def Has (r : Rule) (H : ℕ) : Prop := ∃ f : Word, OK r H f

theorem extend (a : Ready r H K P f) (J : ℕ)
    (eq : J=H+2*K*((J-H)/(2*K))) : Has r J := by
  have loop (i : ℕ) : ∃ v, Ready r (H+2*K*i) K P v := by
    induction i with
    | zero => exact ⟨f,by simpa using a⟩
    | succ i ih =>
      obtain ⟨v,hv⟩ := ih
      rw [Nat.mul_succ,← Nat.add_assoc]
      exact ⟨_,again hv⟩
  obtain ⟨w,rw'⟩ := loop ((J-H)/(2*K))
  rw [eq]
  exact ⟨w,rw'.toOK⟩

end OddHeight.Strip
#print axioms OddHeight.Strip.grow_unique
#print axioms OddHeight.Strip.repeated
#print axioms OddHeight.Strip.extend
