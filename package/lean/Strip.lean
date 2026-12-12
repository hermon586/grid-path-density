import Select

namespace Grid.Density

-- Track a sequence of columns with a two-cell offset from the main band.
def Safe (a j : Nat) (c : Col) := ∀ i, 0<i → j<i+a+2 → c i=0
def Track (a w : Nat) (z : Col) :=
  ∃ f : Nat → Col, f 0=seed ∧ f w=z ∧
    (∀ j, j<w → Step (f j) (f (j+1))) ∧ ∀ j, j≤w → Safe a j (f j)

theorem startTrack (a w : Nat) : Track a w seed := by
  exact ⟨fun _ => seed,rfl,rfl,fun _ _ => clearStep seed,
    fun _ _ i hi _ => by simp [seed,Nat.ne_of_gt hi]⟩

theorem extendTrack {a w : Nat} {x y : Col} (h : Track a w x)
    (s : Step x y) (safe : Safe a (w+1) y) : Track a (w+1) y := by
  obtain ⟨f,f0,fw,steps,prev⟩ := h
  have nw : ¬w+1≤w := by omega
  refine ⟨fun j => if j≤w then f j else y,by simp [f0],by simp [nw],?_,?_⟩
  · intro j hj
    by_cases e : j=w
    · subst j; simpa [fw,nw] using s
    simpa [show j≤w by omega,show j+1≤w by omega] using steps j (by omega)
  intro j hj
  by_cases e : j=w+1
  · subst j; simpa [nw] using safe
  simp only [if_pos (show j≤w by omega)]
  exact prev _ (by omega)

def crop (e : Nat) (x : Col) : Col := fun i => if i≤e then x i else 0

theorem cropPoint {e i v : Nat} (hi : i≤e) : crop e (point i v) = point i v := by
  funext r
  by_cases le : r≤e
  · simp [crop,le]
  simp [crop,le,point,band,show r≠0 by omega,show ¬r≤i by omega]

theorem cropStep {x y : Col} (s : Step x y) (e : Nat) : Step (crop e x) (crop e y) := by
  refine ⟨by simp [crop,s.1],?_⟩
  intro i hi
  by_cases le : i≤e
  · simpa [crop,le,show i-1≤e by omega] using s.2 i hi
  exact Or.inl (by simp [crop,le])

-- Clipping a whole block below its output row preserves all earlier rows.
theorem trackRun {a w e l : Nat} {x y : Col} (start : Track a w (crop e x))
    (le : e+a+2≤w+1) (run : Run 0 x l y) : Track a (w+l) (crop e y) := by
  induction run with
  | nil => exact start
  | @snoc l u v _ step _ ih =>
    apply extendTrack ih (cropStep step e)
    intro i _ bound
    simp [crop,show ¬i≤e by omega]

def firstX (a : Nat) := a+1047556+5120+3
def endRow (l : Nat) := 1047556+l*5119
def endCol (a l : Nat) := firstX a - 1 + l*5123

theorem stripBlocks (a l k : Nat) (hk : k < radix 1024 ^ l) :
    Track a (endCol a l) (point (endRow l) k) := by
  induction l generalizing k with
  | zero =>
    rw [Nat.pow_zero] at hk
    have zero : point (endRow 0) k=seed := by
      funext i
      simp [point,band,seed,show k=0 by omega]
    rw [zero]
    exact startTrack _ _
  | succ l ih =>
    rw [Nat.pow_succ] at hk
    have pos : 0<radix 1024 := pPositive _ _
    have prev := ih (k/radix 1024) ((Nat.div_lt_iff_lt_mul pos).mpr hk)
    have run := block (q:=1024) (y:=endRow l) (a:=k/radix 1024)
      (by decide) (by unfold endRow; omega) (Nat.mod_lt k pos) (endRow (l+1))
    rw [Nat.div_add_mod,show endRow l+5*1024-1=endRow (l+1) by
      unfold endRow; rw [Nat.add_mul]; omega] at run
    have h : Track a (endCol a l) (crop (endRow (l+1)) (point (endRow l) (k/radix 1024))) := by
      rw [cropPoint (by unfold endRow; rw [Nat.add_mul]; omega)]
      exact prev
    have out := trackRun h (by unfold endRow endCol firstX; rw [Nat.add_mul]; omega) run
    change Track a (endCol a l + 5123) (crop (endRow (l+1)) (point (endRow (l+1)) k)) at out
    rw [cropPoint (Nat.le_refl _),show endCol a l+5123=endCol a (l+1) by
      unfold endCol; rw [Nat.add_mul]; omega] at out
    exact out

theorem padding {a w e k : Nat} (h : Track a w (point e k)) (he : 2≤e)
    (le : e+a+2≤w) (d : Nat) : Track a (w+d) (point e k) := by
  induction d with
  | zero => exact h
  | succ d ih =>
    apply extendTrack ih (pointStep he (pointAt (by omega)))
    intro i hi bound
    simp [point,band,show i≠0 by omega,show ¬i≤e by omega]

theorem fine {m k : Nat} (hm : 2^30≤m) (hk : k < radix 1024 ^ blocks m) :
    ∃ f : Nat → Col, (∀ j, j<m → Step (f j) (f (j+1))) ∧
      (∀ j, j≤m → Safe (m/128) j (f j)) ∧
      (∀ j, j≤m → f j 0=1) ∧ f m (m-m/128-2) = k := by
  let a := m/128
  let e := endRow (blocks m)
  let w := endCol a (blocks m)
  have h := stripBlocks a (blocks m) k hk
  have small : w≤m-1 := by
    have := (packing hm).2.2
    unfold w endCol firstX a
    omega
  have le : e+a+2≤w := by unfold w e endRow endCol firstX; omega
  have he : 2≤e := by unfold e endRow; omega
  have padded := padding h he le (m-1-w)
  rw [show endCol a (blocks m)+(m-1-w)=m-1 by change w+(m-1-w)=m-1; omega] at padded
  have go : Step (point e k) (band e (m-a-2) (fun _ => k)) := by
    apply vertical he (pointAt (by omega))
    intro i hi _
    simp [point,band,show i≠0 by omega,show ¬i≤endRow (blocks m) by omega]
  have final := extendTrack padded go (by
    intro i hi bound
    simp [band,show i≠0 by omega,show ¬i≤m-a-2 by omega])
  rw [show m-1+1=m by omega] at final
  obtain ⟨f,f0,fm,s,safe⟩ := final
  refine ⟨f,s,safe,?_,?_⟩
  · intro j hj
    cases j with
    | zero => rw [f0]; rfl
    | succ j => exact (s j (by omega)).1
  change f m (m-a-2)=k
  rw [fm]
  simp [band,show m-a-2≠0 by omega,show e≤m-a-2 by omega]

#print axioms stripBlocks
#print axioms fine
end Grid.Density
