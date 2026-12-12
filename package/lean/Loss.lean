import Gap

namespace Grid

-- A deficit propagates to both successors. Further blockers may increase it.
def loss (p : Nat → Nat → Nat) (j i : Nat) := P j i - p j i

variable {n : Nat} {mask : Nat → Nat → Bool} {p : Nat → Nat → Nat}

theorem lossJoin (t : Tally n mask p) {j i : Nat} (hj : j+1<n) (hi : i+1<n) :
    loss p j (i+1) + loss p (j+1) i ≤ loss p (j+1) (i+1) := by
  have u := tallyLe t j (i+1) (by omega) hi
  have v := tallyLe t (j+1) i hj (by omega)
  have w := t (j+1) hj (i+1) hi
  simp only [Nat.succ_ne_zero, if_false,Nat.add_sub_cancel] at w
  unfold loss
  rw [P.eq_3]
  split at w <;> omega

theorem lossRight (t : Tally n mask p) {j i : Nat} (hj : j+1<n) (hi : i<n) :
    loss p j i ≤ loss p (j+1) i := by
  cases i with
  | succ i => have := lossJoin t hj hi; omega
  | zero =>
    unfold loss
    rw [P.eq_2,flipP j 0,P.eq_1,t _ hj 0 hi]
    split <;> simp <;> omega

theorem lossDown (t : Tally n mask p) {j i : Nat} (hj : j<n) (hi : i+1<n) :
    loss p j i ≤ loss p j (i+1) := by
  cases j with
  | succ j => have := lossJoin t hj hi; omega
  | zero =>
    unfold loss
    rw [P.eq_1,P.eq_1,t 0 hj _ hi]
    split <;> simp <;> omega

theorem propagate (t : Tally n mask p) (j i r s : Nat)
    (hj : j+r<n) (hi : i+s<n) :
    loss p j i * P r s ≤ loss p (j+r) (i+s) := by
  induction r generalizing s with
  | zero =>
    induction s with
    | zero => simp [P]
    | succ s ih =>
      have h := ih (by omega)
      rw [P.eq_1] at h ⊢
      exact Nat.le_trans h (lossDown t hj hi)
  | succ r ih =>
    induction s with
    | zero =>
      have h := ih 0 (by omega) hi
      rw [flipP r 0,P.eq_1] at h
      rw [P.eq_2]
      exact Nat.le_trans h (lossRight t hj hi)
    | succ s prev =>
      have a := ih (s+1) (by omega) hi
      have b := prev (by omega)
      rw [P.eq_3,Nat.mul_add]
      exact Nat.le_trans (Nat.add_le_add a b) (lossJoin t hj hi)

-- (a,b) are distances down and left from the top right.
def costAt (m a b : Nat) := P a (m-b) * P (m-a) b

theorem swapCost (m a b : Nat) : costAt m a b = costAt m b a := by
  unfold costAt
  rw [flipP a (m-b),flipP (m-a) b,Nat.mul_comm]

theorem blockedLoss {m j i : Nat} (t : Tally (m+1) mask p)
    (hj : j≤m) (hi : i≤m) (closed : mask j i=false) :
    costAt m i (m-j) ≤ loss p m m := by
  have h := propagate t j i (m-j) (m-i) (by omega) (by omega)
  rw [show j+(m-j)=m by omega, show i+(m-i)=m by omega] at h
  have z : p j i = 0 := by rw [t j (by omega) i (by omega),closed]; rfl
  rw [show loss p j i=P j i by simp [loss,z]] at h
  unfold costAt
  rw [show m-(m-j)=j by omega,flipP i j,flipP (m-i) (m-j)]
  exact h

-- Compare two neighboring costs after clearing the denominators.
theorem costStep {m a b : Nat} (h : a+b<m) :
    costAt m a b ≤ costAt m (a+1) b := by
  let j := m-b
  let u := m-(a+1)
  have le : (a+1)*(u+b+1) ≤ (a+j+1)*(u+1) := by
    have product := Nat.mul_le_mul (by omega : a+1≤j) (by omega : b≤u+1)
    rw [show u+b+1=u+1+b by omega, show a+j+1=a+1+j by omega,
        Nat.mul_add (a+1) (u+1), Nat.add_mul (a+1) j]
    omega
  unfold costAt
  rw [show m-a=u+1 by omega]
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (Nat.succ_pos a) (Nat.succ_pos u))
  simp only [Nat.succ_eq_add_one]
  calc
    _ = (P a j * P u b) * ((a+1)*(u+b+1)) := by
      rw [Nat.mul_mul_mul_comm,weight u b]; unfold j; ac_rfl
    _ ≤ (P a j * P u b) * ((a+j+1)*(u+1)) := Nat.mul_le_mul_left _ le
    _ = _ := by
      rw [Nat.mul_mul_mul_comm,← weight a j]; unfold j u; ac_rfl

theorem costMonotone {m a b i j : Nat} (ha : a≤i) (hb : b≤j) (h : i+j≤m) :
    costAt m a b ≤ costAt m i j := by
  suffices ∀ x y z, x≤y → y+z≤m → costAt m x z ≤ costAt m y z by
    apply Nat.le_trans (this a i b ha (by omega))
    rw [swapCost m i b,swapCost m i j]
    exact this b j i hb (by omega)
  intro x y z xy yz
  induction y with
  | zero => rw [show x=0 by omega]; exact Nat.le_refl _
  | succ y ih =>
    by_cases hit : x=y+1
    · rw [hit]; exact Nat.le_refl _
    exact Nat.le_trans (ih (by omega) (by omega)) (costStep (by omega))

theorem pInc (a b : Nat) : P a b ≤ P (a+1) b := by
  cases b with
  | zero => rw [flipP a 0,P.eq_1,P.eq_2]; exact Nat.le_refl _
  | succ b => rw [P.eq_3]; omega

theorem pMono {a b : Nat} (h : a≤b) (x : Nat) : P a x ≤ P b x := by
  induction b with
  | zero => rw [show a=0 by omega]; exact Nat.le_refl _
  | succ b ih =>
    by_cases e : a=b+1
    · rw [e]; exact Nat.le_refl _
    exact Nat.le_trans (ih (by omega)) (pInc b x)

-- Pascal induction in place of a subset-counting argument.
theorem pSplit (x a b : Nat) : P x (a+b) ≤ P x a * P x b := by
  induction x generalizing b with
  | zero => simp [P]
  | succ x ih =>
    induction b with
    | zero => simp [P]
    | succ b prev =>
      have z := Nat.mul_le_mul_right (P x (b+1)) (pInc x a)
      rw [Nat.add_succ a b, P.eq_3 (x) (a+b), P.eq_3 x b, Nat.mul_add]
      exact Nat.add_le_add (Nat.le_trans (ih (b+1)) z) prev

def binom (m d : Nat) := P (m-d) d

theorem atLayer {m a b : Nat} :
    binom m (a+b) ≤ costAt m a b := by
  unfold binom costAt
  rw [flipP a (m-b)]
  exact Nat.le_trans (pSplit _ _ _) (Nat.mul_le_mul (pMono (by omega) a) (pMono (by omega) b))

theorem outside {m a b d : Nat} (h : d≤a+b) (upper : a+b≤m) :
    binom m d ≤ costAt m a b := by
  let x := min a d
  have eq : x+(d-x)=d := by unfold x; omega
  have lo : d-x ≤ b := by unfold x; omega
  have w := atLayer (m:=m) (a:=x) (b:=d-x)
  rw [eq] at w
  exact Nat.le_trans w (costMonotone (Nat.min_le_left _ _) lo upper)

theorem awayFromCorners {m d j i : Nat} (t : Tally (m+1) mask p)
    (hj : j≤m) (hi : i≤m) (closed : mask j i=false)
    (ne : d≤i+(m-j)) (sw : d≤j+(m-i)) :
    binom m d ≤ loss p m m := by
  apply Nat.le_trans _ (blockedLoss t hj hi closed)
  by_cases side : i≤j
  · exact outside ne (by omega)
  have eq : costAt m i (m-j) = costAt m j (m-i) := by
    simp only [costAt,show m-(m-j)=j by omega,show m-(m-i)=i by omega]
    rw [flipP i j,flipP (m-i) (m-j)]
  rw [eq]
  exact outside sw (by omega)

#print axioms awayFromCorners
end Grid
