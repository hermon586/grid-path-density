import Boundary

namespace Grid

abbrev Code := Bool × Bool × Bool

def codes : List Code :=
  [(false,false,false),(false,false,true),(false,true,false),(false,true,true),
   (true,false,false),(true,false,true),(true,true,false),(true,true,true)]

def oriented (m : Nat) (c : Code) : Mask :=
  let u := nearMask m c.2.1 c.2.2
  if c.1 then trans u else u

def boundaryBoard (m : Nat) (c : Code) : Board (m+1) :=
  fun j i => oriented m c j.val i.val

theorem boundaryCount {m : Nat} (hm : 2≤m) (c : Code) :
    boardCount (boundaryBoard m c) + (m+1) = P m m := by
  have t : Tally (m+1) (oriented m c) (fun j i =>
      (routes (extend (boundaryBoard m c)) j i).length) := by
    intro j hj i hi
    have h := routeTally (m+1) (extend (boundaryBoard m c)) j hj i hi
    have e : extend (boundaryBoard m c) j i = oriented m c j i := by
      simp [extend,hj,hi,boundaryBoard]
    rw [e] at h
    exact h
  rcases c with ⟨dir,l,x⟩
  cases dir with
  | false => exact nearLoss (l:=l) (x:=x) t hm
  | true => exact nearLoss (l:=l) (x:=x) (transposeTally t) hm

-- Decode the three independent bits by inspecting the two corners
-- and their neighbors. A left inverse proves all eight boards distinct.
def decode (m : Nat) (b : Board (m+1)) : Code :=
  let u := extend b
  if u m 1 && u (m-1) 0 then (true,u 1 m,u 0 m)
  else (false,u m 1,u m 0)

theorem decodeBoard {m : Nat} (hm : 2≤m) (c : Code) :
    decode m (boundaryBoard m c) = c := by
  rcases c with ⟨dir,l,x⟩
  cases dir <;> cases l <;> simp [decode,extend,boundaryBoard,oriented,trans,nearMask,
    show 1<m+1 by omega,show m-1<m+1 by omega,show m-1≠m by omega,
    show 0≠m by omega,show 1≠m by omega,show m≠0 by omega,show 0≠m-1 by omega,
    show m-1≠0 by omega,show m≠m-1 by omega,show m≠1 by omega]

theorem hasBlocker {m : Nat} (hm : 2≤m) (b : Board (m+1))
    (eq : boardCount b + (m+1) = P m m) :
    ∃ j i, j≤m ∧ i≤m ∧ ¬(j=m ∧ i=0) ∧ ¬(j=0 ∧ i=m) ∧ extend b j i=false := by
  apply Classical.byContradiction
  intro none
  have pair : b = pairBoard m (extend b m 0) (extend b 0 m) := by
    funext j i
    have e : b j i = extend b j.val i.val := by simp [extend]
    rw [e]
    unfold pairBoard pairMask
    split
    next h => rw [h.1,h.2]
    next ne =>
      split
      next h => rw [h.1,h.2]
      next sw =>
        cases h : extend b j.val i.val with
        | true => rfl
        | false => exact False.elim (none ⟨_,_,Nat.le_of_lt_succ j.isLt,
            Nat.le_of_lt_succ i.isLt,ne,sw,h⟩)
  have z := pairCount (by omega : 0<m) (extend b m 0) (extend b 0 m)
  rw [← pair] at z
  unfold dropBit at z
  split at z <;> split at z <;> omega

theorem allEight {m : Nat} (hm : 2≤m) (b : Board (m+1))
    (eq : boardCount b + (m+1) = P m m) : ∃ c, boundaryBoard m c = b := by
  obtain ⟨j,i,hj,hi,ne,sw,h⟩ := hasBlocker hm b eq
  have t := routeTally (m+1) (extend b)
  have z : loss (fun a d => (routes (extend b) a d).length) m m = m+1 := by
    change P m m - boardCount b = m+1
    omega
  by_cases side : i≤j
  · obtain ⟨l,x,e⟩ := neClass t hm z hj side ne h
    refine ⟨(false,l,x),?_⟩
    funext a d
    have w := e a d (Nat.le_of_lt_succ a.isLt) (Nat.le_of_lt_succ d.isLt)
    simpa [boundaryBoard,oriented,extend] using w.symm
  obtain ⟨l,x,e⟩ := neClass (transposeTally t) hm z hi (by omega : j≤i) (by omega) h
  refine ⟨(true,l,x),?_⟩
  funext a d
  have w := e d a (Nat.le_of_lt_succ d.isLt) (Nat.le_of_lt_succ a.isLt)
  simpa [boundaryBoard,oriented,trans,extend] using w.symm

theorem eightAtBoundary (n : Nat) (hn : 3≤n) : HasFrequency n (maximum n - n) 8 := by
  cases n with
  | zero => omega
  | succ m =>
    have hm : 2≤m := by omega
    refine ⟨codes.map (boundaryBoard m),?_,rfl,?_⟩
    · apply List.pairwise_map.mpr
      have nd : codes.Nodup := by decide
      apply List.Pairwise.imp _ nd
      intro a b ne h
      have z := congrArg (decode m) h
      rw [decodeBoard hm,decodeBoard hm] at z
      exact ne z
    intro b
    change _ ↔ boardCount b = P m m - (m+1)
    rw [List.mem_map]
    constructor
    · rintro ⟨c,_,rfl⟩
      have := boundaryCount hm c
      omega
    intro eq
    have cap : m+1 ≤ P m m := by
      rw [← oneStepP m]
      exact pMono (by omega) m
    obtain ⟨c,e⟩ := allEight hm b (by omega)
    refine ⟨c,?_,e⟩
    rcases c with ⟨dir,l,x⟩
    cases dir <;> cases l <;> cases x <;> decide

theorem forbiddenInterval (n : Nat) (hn : 4≤n) :
    Attainable n (maximum n - n) ∧ Attainable n (maximum n - 2) ∧
    ∀ k, maximum n - n < k → k < maximum n - 2 → ¬Attainable n k := by
  obtain ⟨_,_,two,absent⟩ := exactTop n (by omega)
  refine ⟨?_,?_,?_⟩
  · apply Classical.byContradiction
    intro bad
    have := frequencyUnique (eightAtBoundary n (by omega)) ((zeroFrequency (by omega)).mpr bad)
    omega
  · apply Classical.byContradiction
    intro bad
    have := frequencyUnique two ((zeroFrequency (by omega)).mpr bad)
    omega
  · intro k lo hi
    have h := absent (maximum n - k) (by omega) (by omega)
    rw [show maximum n - (maximum n - k) = k by omega] at h
    exact (zeroFrequency (by omega)).mp h

#print axioms forbiddenInterval
#print axioms boundaryCount
#print axioms decodeBoard
#print axioms allEight
#print axioms eightAtBoundary
end Grid
