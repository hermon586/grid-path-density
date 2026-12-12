import Std

/- A column contains the number of paths arriving at each row.
   Column zero is a virtual source immediately left of the board. -/
namespace Grid
abbrev Col := Nat → Nat
def seed : Col := fun r => if r = 0 then 1 else 0
def Step (x y : Col) : Prop :=
  y 0 = 1 ∧ ∀ r, 0 < r → y r = 0 ∨ y r = x r + y (r-1)

def Blank (cap : Nat) (x : Col) : Prop := ∀ r, 0 < r → r ≤ cap → x r = 0

inductive Run (cap : Nat) (x : Col) : Nat → Col → Prop where
  | nil : Run cap x 0 x
  | snoc {w : Nat} {y z : Col} : Run cap x w y → Step y z → Blank cap z →
      Run cap x (w+1) z

variable {x y z : Col} {w v c : Nat}
theorem append (h : Run c x w y) (g : Run c y v z) : Run c x (w+v) z := by
  induction g with
  | nil => exact h
  | snoc _ s b ih => exact .snoc ih s b

theorem push (h : Run 0 x w y) (s : Step y z) : Run 0 x (w+1) z :=
  .snoc h s (by intro r hr h0; omega)

def mix (c : Nat) (a b : Col) : Col := fun r => if r ≤ c then a r else b r

theorem stack {a b : Col} (u : Run 0 a w b) (l : Run (c+1) x w y) :
    Run 0 (mix c a x) w (mix c b y) := by
  induction u generalizing y with
  | nil => cases l; exact .nil
  | @snoc w p q _ s _ ih =>
    cases l with
    | @snoc _ t _ hl st clear =>
      apply push (ih hl)
      constructor
      · simp [mix,s.1]
      intro r hr
      by_cases h : r ≤ c
      · simpa [mix,h,show r-1 ≤ c by omega] using s.2 r hr
      by_cases h' : r=c+1
      · left; simp [mix,h,clear r hr (by omega)]
      simpa [mix,h,show ¬r-1 ≤ c by omega] using st.2 r hr

def band (lo hi : Nat) (f : Col) : Col := fun r =>
  if r = 0 then 1 else if lo ≤ r ∧ r ≤ hi then f r else 0

def point (i a : Nat) : Col := band i i (fun _ => a)

theorem bandStep {l h : Nat} {f : Col}
    (he : ∀ r, 0 < r → l ≤ r → r ≤ h → f r = x r + band l h f (r-1)) :
    Step x (band l h f) := by
  constructor
  · simp [band]
  intro r hr
  by_cases active : l ≤ r ∧ r ≤ h
  · right
    rw [show band l h f r = f r by simp [band, Nat.ne_of_gt hr, active]]
    exact he r hr active.1 active.2
  left; simp [band, Nat.ne_of_gt hr, active]

theorem bandBlank {l h : Nat} {f : Col} (hc : c < l) : Blank c (band l h f) := by
  intro r hr rc
  simp [band, Nat.ne_of_gt hr, show ¬l ≤ r by omega]

theorem pointStep {i a : Nat} (hi : 2 ≤ i) (ha : x i = a) : Step x (point i a) := by
  apply bandStep
  intro r _ h g
  have : r = i := by omega
  subst r
  simp [band, ha, show i-1 ≠ 0 by omega,show ¬i ≤ i-1 by omega]

theorem pointAt {i a : Nat} (hi : 0 < i) : point i a i = a := by
  simp [point,band,Nat.ne_of_gt hi]

theorem clearStep (x : Col) : Step x seed := by
  exact ⟨rfl, fun r hr => Or.inl (by simp [seed,Nat.ne_of_gt hr])⟩

theorem vertical {i j a : Nat} (hi : 2 ≤ i) (ha : x i = a)
    (hz : ∀ r, i < r → r ≤ j → x r = 0) : Step x (band i j (fun _ => a)) := by
  apply bandStep
  intro r _ h g
  by_cases e : r=i
  · subst r
    simp [ha,band,show i-1 ≠ 0 by omega,show ¬i ≤ i-1 by omega]
  simp [hz r (by omega) g,band,show r-1 ≠ 0 by omega,
    show i ≤ r-1 by omega,show r-1 ≤ j by omega]

-- The board itself is a Boolean mask. Tally is its path-count recurrence.
def Tally (n : Nat) (openCell : Nat → Nat → Bool) (p : Nat → Nat → Nat) : Prop :=
  ∀ j, j < n → ∀ i, i < n → p j i =
    if openCell j i then
      (if j = 0 then (if i = 0 then 1 else 0) else p (j-1) i) +
      (if i = 0 then 0 else p j (i-1))
    else 0

def Attainable (n k : Nat) : Prop :=
  ∃ mask p, Tally n mask p ∧ p (n-1) (n-1) = k

theorem history (h : Run 0 seed w y) :
    ∃ a : Nat → Col, a 0 = seed ∧ a w = y ∧ ∀ j, j < w → Step (a j) (a (j+1)) := by
  induction h with
  | nil => exact ⟨fun _ => seed,rfl,rfl,by intro j hj; omega⟩
  | @snoc w y z _ s _ ih =>
    obtain ⟨a,h0,hw,hs⟩ := ih
    refine ⟨fun j => if j ≤ w then a j else z,by simp [h0],by simp [show ¬ w+1 ≤ w by omega],?_⟩
    intro j hj
    by_cases he : j=w
    · subst j; simpa [hw,show ¬ w+1 ≤ w by omega] using s
    simpa [show j ≤ w by omega, show j+1 ≤ w by omega] using hs j (by omega)

theorem realize {n : Nat} (hn : 0 < n) (h : Run 0 seed n y) :
    Attainable n (y (n-1)) := by
  obtain ⟨a,h0,hw,steps⟩ := history h
  refine ⟨fun j i => decide (a (j+1) i ≠ 0),fun j => a (j+1),?_,?_⟩
  · intro j hj i _
    have prev : (if j = 0 then (if i = 0 then 1 else 0) else a (j-1+1) i) = a j i := by
      by_cases e : j=0
      · subst j; simp [h0,seed]
      simp [e,show j-1+1=j by omega]
    rw [prev]
    by_cases e : i=0
    · subst i
      have t : a j 0 = 1 := by
        cases j with
        | zero => rw [h0]; rfl
        | succ j => exact (steps j (by omega)).1
      simp [(steps j hj).1,t]
    simp only [e,if_false,decide_eq_true_eq]
    rcases (steps j hj).2 i (by omega) with hz|he
    · simp [hz]
    by_cases h' : a (j+1) i = 0
    · simp [h']
    simpa [h'] using he
  · simp [show n-1+1=n by omega,hw]
end Grid
