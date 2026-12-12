import Counts

namespace Grid

-- Each labelled board is a finite function. No extra bits outside the square.
abbrev Board (n : Nat) := Fin n → Fin n → Bool

def extend {n : Nat} (b : Board n) : Mask :=
  fun j i => if hj : j<n then if hi : i<n then b ⟨j,hj⟩ ⟨i,hi⟩ else false else false

def boardCount {n : Nat} (b : Board n) :=
  (routes (extend b) (n-1) (n-1)).length

theorem boardEquivalence {n k : Nat} (hn : 0<n) :
    Attainable n k ↔ ∃ b : Board n, boardCount b = k := by
  constructor
  · rintro ⟨u,p,t,eq⟩
    let b : Board n := fun j i => u j.val i.val
    have tb : Tally n (extend b) p := by
      intro j hj i hi
      simp only [extend,dif_pos hj,dif_pos hi,b]
      exact t j hj i hi
    exact ⟨b,(routeCount tb _ _ (by omega) (by omega)).symm.trans eq⟩
  · rintro ⟨b,eq⟩
    exact ⟨_,_,routeTally n (extend b),eq⟩

theorem oneStepP (m : Nat) : P 1 m = m+1 := by
  have w := weight 0 m
  simpa [P.eq_1] using w

theorem edgeCost (m : Nat) : costAt m 1 0 = m+1 := by
  unfold costAt
  rw [flipP (m-1) 0,P.eq_1,Nat.mul_one,Nat.sub_zero,oneStepP]

theorem nonCornerCost {m a b : Nat} (pos : 0<a+b) (half : a+b≤m) :
    m+1 ≤ costAt m a b := by
  rw [← edgeCost m]
  by_cases ha : 0<a
  · exact costMonotone ha (Nat.zero_le _) half
  rw [swapCost m a b]
  exact costMonotone (by omega) (Nat.zero_le _) (by omega)

-- A noncorner blocker loses at least n paths, one more than C(n−1,1).
theorem isolated {m j i : Nat} {u : Mask} {p : Nat → Nat → Nat}
    (t : Tally (m+1) u p) (hj : j≤m) (hi : i≤m) (closed : u j i=false)
    (high : P m m < p m m + (m+1)) :
    (j=m ∧ i=0) ∨ (j=0 ∧ i=m) := by
  apply Classical.byContradiction
  intro other
  have z := blockedLoss t hj hi closed
  have lower : m+1 ≤ costAt m i (m-j) := by
    by_cases side : i≤j
    · exact nonCornerCost (by omega) (by omega)
    have eq : costAt m i (m-j) = costAt m j (m-i) := by
      simp only [costAt,show m-(m-j)=j by omega,show m-(m-i)=i by omega]
      rw [flipP i j,flipP (m-i) (m-j)]
    rw [eq]
    exact nonCornerCost (by omega) (by omega)
  unfold loss at z
  omega

def pairMask (m : Nat) (x y : Bool) : Mask :=
  fun j i => if j=m ∧ i=0 then x else if j=0 ∧ i=m then y else true

def pairBoard (m : Nat) (x y : Bool) : Board (m+1) :=
  fun j i => pairMask m x y j.val i.val

theorem onlyPairs {m : Nat} (b : Board (m+1))
    (high : P m m < boardCount b + (m+1)) :
    ∃ x y, b = pairBoard m x y := by
  refine ⟨extend b m 0,extend b 0 m,?_⟩
  funext j i
  have eq : b j i = extend b j.val i.val := by simp [extend]
  rw [eq]
  unfold pairBoard pairMask
  split
  next h => rw [h.1,h.2]
  next ne =>
    split
    next h => rw [h.1,h.2]
    next sw =>
      cases closed : extend b j.val i.val with
      | true => rfl
      | false =>
        have z := isolated (routeTally (m+1) (extend b)) (Nat.le_of_lt_succ j.isLt)
          (Nat.le_of_lt_succ i.isLt) closed high
        exact False.elim (z.elim ne sw)

def dropBit (x : Bool) : Nat := if x then 0 else 1

-- The top-right path contributes one unit along the last column.
-- The bottom-left path contributes one unit along the last row.
theorem pairTally {m : Nat} (hm : 0<m) {x y : Bool} {p : Nat → Nat → Nat}
    (t : Tally (m+1) (pairMask m x y) p) (j i : Nat) (hj : j≤m) (hi : i≤m) :
    p j i + (if j=m then dropBit x else 0) + (if i=m then dropBit y else 0) = P j i := by
  induction j generalizing i with
  | zero =>
    induction i with
    | zero =>
      rw [t 0 (by omega) 0 (by omega)]
      simp [pairMask,P,Ne.symm (Nat.ne_of_gt hm)]
    | succ i ih =>
      have prev := ih (by omega)
      have nz : 0≠m := by omega
      simp only [if_neg nz,if_neg (show i≠m by omega),P.eq_1,Nat.add_zero] at prev
      rw [t 0 (by omega) (i+1) (by omega)]
      simp only [pairMask,Nat.succ_ne_zero,Nat.add_sub_cancel,if_false,if_true,P.eq_1,P.eq_2]
      by_cases hit : i+1=m <;> cases y <;> simp [pairMask,nz,hit,prev,dropBit,P]
  | succ j ih =>
    induction i with
    | zero =>
      have prev := ih 0 (by omega) hi
      have nz : 0≠m := by omega
      rw [flipP j 0,P.eq_1,if_neg (show j≠m by omega),if_neg nz] at prev
      simp only [Nat.add_zero] at prev
      rw [t (j+1) (by omega) 0 (by omega)]
      simp only [pairMask,Nat.succ_ne_zero,Nat.add_sub_cancel,if_false,if_true,P.eq_1,P.eq_2]
      by_cases hit : j+1=m <;> cases x <;> simp [pairMask,nz,hit,prev,dropBit,P]
    | succ i prev =>
      have a := ih (i+1) (by omega) hi
      have b := prev (by omega)
      rw [if_neg (show j≠m by omega)] at a
      rw [if_neg (show i≠m by omega)] at b
      rw [t (j+1) (by omega) (i+1) (by omega),P.eq_3]
      simp only [pairMask,Nat.succ_ne_zero,and_false,false_and,if_false,if_true,
        Nat.add_sub_cancel]
      omega

theorem pairCount {m : Nat} (hm : 0<m) (x y : Bool) :
    boardCount (pairBoard m x y) + dropBit x + dropBit y = P m m := by
  have t : Tally (m+1) (pairMask m x y) (fun j i =>
      (routes (extend (pairBoard m x y)) j i).length) := by
    intro j hj i hi
    have h := routeTally (m+1) (extend (pairBoard m x y)) j hj i hi
    have e : extend (pairBoard m x y) j i = pairMask m x y j i := by
      simp [extend,hj,hi,pairBoard]
    rw [e] at h
    exact h
  simpa only [boardCount,Nat.add_sub_cancel,if_true] using
    pairTally hm t m m (Nat.le_refl _) (Nat.le_refl _)

theorem pairUnique {m : Nat} (hm : 0<m) {x y u v : Bool} :
    pairBoard m x y = pairBoard m u v ↔ x=u ∧ y=v := by
  constructor
  · intro h
    have a := congrFun (congrFun h ⟨m,by omega⟩) ⟨0,by omega⟩
    have b := congrFun (congrFun h ⟨0,by omega⟩) ⟨m,by omega⟩
    simp [pairBoard,pairMask,show 0≠m by omega] at a b
    exact ⟨a,b⟩
  · rintro ⟨rfl,rfl⟩
    rfl

#print axioms boardEquivalence
#print axioms onlyPairs
#print axioms pairCount
#print axioms pairUnique
end Grid
