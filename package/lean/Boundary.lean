import Frequencies
namespace Grid

def trans (u : Mask) : Mask := fun j i => u i j

theorem transposeTally {n : Nat} {u : Mask} {p} (t : Tally n u p) :
    Tally n (trans u) (fun j i => p i j) := by
  intro j hj i hi
  dsimp only
  rw [t i hi j hj]
  unfold trans
  cases j <;> cases i <;> simp [Nat.add_comm]

theorem pPositive (j i : Nat) : 1 ≤ P j i := by
  have z := pMono (Nat.zero_le j) i
  rwa [P.eq_1] at z

theorem twoSteps {m i : Nat} (hm : 0<m) (hi : 2≤i) : m+1 < P m i := by
  rw [flipP]
  apply Nat.lt_of_lt_of_le _ (pMono hi m)
  cases m with
  | zero => omega
  | succ m =>
    rw [P.eq_3 1 m,oneStepP]
    have := pPositive (Nat.succ 1) m
    simp only [Nat.succ_eq_add_one] at *
    omega

theorem deepCost {m a b : Nat} (hm : 2≤m) (far : 2≤a+b) (half : a+b≤m) :
    m+1 < costAt m a b := by
  have edge : m+1 < costAt m 2 0 := by
    unfold costAt
    rw [Nat.sub_zero,flipP (m-2) 0,P.eq_1,Nat.mul_one,flipP 2 m]
    exact twoSteps (by omega) (by omega)
  by_cases ha : 2≤a
  · exact Nat.lt_of_lt_of_le edge (costMonotone ha (by omega) half)
  by_cases hb : 2≤b
  · rw [swapCost]
    exact Nat.lt_of_lt_of_le edge (costMonotone hb (by omega) (by omega))
  rw [show a=1 by omega,show b=1 by omega]
  unfold costAt
  rw [flipP (m-1) 1,oneStepP,show m-1+1=m by omega]
  have := Nat.mul_le_mul_right m hm
  omega

variable {m : Nat} {u : Mask} {p : Nat → Nat → Nat}

theorem lossMono (t : Tally (m+1) u p) {j i s r : Nat}
    (x : j≤s) (y : i≤r) (hs : s≤m) (hr : r≤m) : loss p j i ≤ loss p s r := by
  have z := propagate t j i (s-j) (r-i) (by omega) (by omega)
  rw [show j+(s-j)=s by omega,show i+(r-i)=r by omega] at z
  exact Nat.le_trans (Nat.le_mul_of_pos_right _ (pPositive _ _)) z

theorem fullLoss (t : Tally (m+1) u p) {j i : Nat}
    (hj : j≤m) (hi : i≤m) (c : u j i=false) : loss p j i = P j i := by
  have z : p j i=0 := by rw [t j (by omega) i (by omega),c]; rfl
  simp [loss,z]

theorem lossSum (t : Tally (m+1) u p) (hm : 2≤m) :
    loss p (m-1) m + loss p m (m-1) ≤ loss p m m := by
  have z := lossJoin t (j:=m-1) (i:=m-1) (by omega) (by omega)
  rwa [show m-1+1=m by omega] at z

-- If the first cell below the corner is blocked, all earlier columns
-- must have zero deficit. Further blockers in the last column cost too much.
theorem belowOnly (t : Tally (m+1) u p) (hm : 2≤m) (eq : loss p m m = m+1)
    (c : u m 1=false) {j i : Nat} (hj : j≤m) (hi : i≤m) (closed : u j i=false) :
    j=m ∧ (i=0 ∨ i=1) := by
  have a := lossSum t hm
  have b := lossMono t (j:=m) (i:=1) (s:=m) (r:=m-1) (by omega) (by omega) (by omega) (by omega)
  rw [fullLoss t (by omega) (by omega) c,flipP m 1,oneStepP] at b
  have z := fullLoss t hj hi closed
  by_cases last : j=m
  · subst j
    have w := lossMono t (j:=m) (i:=i) (s:=m) (r:=m) (by omega) hi (by omega) (by omega)
    by_cases far : 2≤i
    · have := twoSteps (by omega : 0<m) far; omega
    omega
  have w := lossMono t (j:=j) (i:=i) (s:=m-1) (r:=m) (by omega) hi (by omega) (by omega)
  have := pPositive j i
  omega

-- The blocker left of the corner accounts for m lost routes via the
-- upper predecessor of the destination and one via its left predecessor.
theorem leftOnly (t : Tally (m+1) u p) (hm : 2≤m) (eq : loss p m m = m+1)
    (c : u (m-1) 0=false) {j i : Nat} (hj : j≤m) (hi : i≤m) (closed : u j i=false) :
    (j=m-1 ∨ j=m) ∧ i=0 := by
  have a := lossSum t hm
  have base := fullLoss t (by omega) (by omega) c
  rw [flipP (m-1) 0,P.eq_1] at base
  have b := propagate t (m-1) 0 1 (m-1) (by omega) (by omega)
  rw [base,oneStepP,Nat.one_mul,show m-1+1=m by omega,Nat.zero_add] at b
  have d := lossJoin t (j:=m-2) (i:=m-1) (by omega) (by omega)
  rw [show m-2+1=m-1 by omega, show m-1+1=m by omega] at d
  have e := lossMono t (j:=m-1) (i:=0) (s:=m-1) (r:=m-1)
    (by omega) (by omega) (by omega) (by omega)
  have z := fullLoss t hj hi closed
  by_cases early : j≤m-2
  · have w := lossMono t early hi (by omega) (by omega)
    have := pPositive j i
    omega
  by_cases top : i=0
  · omega
  have lower := pMono (by omega : 1≤i) j
  rw [oneStepP,flipP i j] at lower
  by_cases last : j=m
  · subst j
    by_cases endRow : i=m
    · subst i; have := twoSteps (by omega : 0<m) hm; omega
    have w := lossMono t (j:=m) (i:=i) (s:=m) (r:=m-1)
      (by omega) (by omega) (by omega) (by omega)
    omega
  have w := lossMono t (j:=j) (i:=i) (s:=m-1) (r:=m) (by omega) hi (by omega) (by omega)
  omega

-- left=true selects the cell left of the top-right corner, false the one below.
def nearMask (m : Nat) (left corner : Bool) : Mask := fun j i =>
  if j=m ∧ i=0 then corner else
  if (if left then j=m-1 ∧ i=0 else j=m ∧ i=1) then false else true

theorem neClass (t : Tally (m+1) u p) (hm : 2≤m) (eq : loss p m m = m+1)
    {s r : Nat} (hs : s≤m) (hr : r≤s) (other : ¬(s=m ∧ r=0)) (c : u s r=false) :
    ∃ left corner, ∀ j i, j≤m → i≤m → u j i = nearMask m left corner j i := by
  have z := blockedLoss t hs (by omega) c
  have adj : r+(m-s) < 2 := by
    apply Nat.lt_of_not_ge
    intro far
    have := deepCost hm far (by omega)
    omega
  by_cases last : s=m
  · subst s
    rw [show r=1 by omega] at c
    refine ⟨false,u m 0,?_⟩
    intro j i hj hi
    simp only [nearMask,Bool.false_eq_true,if_false]
    split
    next e => rw [e.1,e.2]
    next nc =>
      split
      next e => rw [e.1,e.2,c]
      next nb =>
        cases closed : u j i with
        | true => rfl
        | false => have := belowOnly t hm eq c hj hi closed; omega
  rw [show s=m-1 by omega,show r=0 by omega] at c
  refine ⟨true,u m 0,?_⟩
  intro j i hj hi
  simp only [nearMask,if_true]
  split
  next e => rw [e.1,e.2]
  next nc =>
    split
    next e => rw [e.1,e.2,c]
    next nb =>
      cases closed : u j i with
      | true => rfl
      | false => have := leftOnly t hm eq c hj hi closed; omega

-- Until the last column the only possible loss is one path in column m−1.
theorem beforeLast {l x : Bool} (t : Tally (m+1) (nearMask m l x) p)
    (hm : 2≤m) {j i : Nat} (hj : j<m) (hi : i≤m) :
    p j i + (if l=true ∧ j=m-1 then 1 else 0) = P j i := by
  induction j generalizing i with
  | zero =>
    induction i with
    | zero =>
      rw [t 0 (by omega) 0 (by omega)]
      cases l <;> simp [nearMask,P,show 0≠m-1 by omega,show 0≠m by omega]
    | succ i ih =>
      have q := ih (by omega)
      simp [show 0≠m-1 by omega,P] at q
      rw [t 0 (by omega) (i+1) (by omega)]
      cases l <;> simp [nearMask,P,show 0≠m-1 by omega,show 0≠m by omega,q]
  | succ j ih =>
    induction i with
    | zero =>
      have a := ih (by omega) (by omega : 0≤m)
      rw [flipP j 0,P.eq_1] at a
      simp [show j≠m-1 by omega] at a
      rw [t (j+1) (by omega) 0 (by omega)]
      cases l <;> simp [nearMask,show j+1≠m by omega,a,P] <;> split <;> simp
    | succ i prev =>
      have a := ih (by omega) hi
      have b := prev (by omega)
      simp only [show j≠m-1 by omega,and_false,if_false,Nat.add_zero] at a
      rw [t (j+1) (by omega) (i+1) (by omega),P.eq_3]
      have op : nearMask m l x (j+1) (i+1)=true := by
        cases l <;> simp [nearMask,show j+1≠m by omega]
      simp only [op,if_true,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel]
      omega

theorem nearLoss {l x : Bool} (t : Tally (m+1) (nearMask m l x) p)
    (hm : 2≤m) : p m m + (m+1) = P m m := by
  have last : ∀ i, 0<i → i≤m → p m i + (if l then i+1 else m+1) = P m i := by
    intro i
    induction i with
    | zero => omega
    | succ i ih =>
      intro pos hi
      have a := beforeLast t hm (by omega : m-1<m) hi
      have step : P m (i+1) = P (m-1) (i+1) + P m i := by
        have w := P.eq_3 (m-1) i
        simpa only [Nat.succ_eq_add_one,show m-1+1=m by omega] using w
      rw [t m (by omega) (i+1) (by omega)]
      simp only [show m≠0 by omega,if_false,Nat.succ_ne_zero,Nat.add_sub_cancel]
      by_cases first : i=0
      · subst i
        cases l with
        | false => simp [nearMask,flipP m 1,oneStepP]
        | true =>
          have b := beforeLast t hm (by omega : m-1<m) (by omega : 0≤m)
          rw [flipP (m-1) 0,P.eq_1] at b
          simp at b
          have q : p m 0=0 := by
            rw [t m (by omega) 0 (by omega)]
            cases x <;> simp [nearMask,b,show m≠0 by omega]
          rw [step,flipP m 0,P.eq_1]
          simp [nearMask,q] at a ⊢
          omega
      have b := ih (by omega) (by omega)
      have op : nearMask m l x m (i+1)=true := by
        cases l <;> simp [nearMask,first]
      rw [op,if_pos rfl,step]
      cases l <;> simp at a b ⊢ <;> omega
  simpa using last m (by omega) (by omega)

#print axioms neClass
#print axioms nearLoss
end Grid
