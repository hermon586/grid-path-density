import Strip
namespace Grid.Density

-- Splice tallies. In the last column the remainder joins the main count
-- at the exceptional cell V and persists through the destination.
def spliced (m : Nat) (g : Nat → Bool) (f : Nat → Col) (r x y : Nat) :=
  if y+m/128+2≤x then f x y else back g m x y + (if x=m then r else 0)

variable {m r : Nat} {g : Nat → Bool} {f : Nat → Col}

theorem supply (hm : 2^30≤m) (top : ∀ j, j≤m → f j 0=1)
    (g : Nat → Bool) (x : Nat) (hx : x≤m) : spliced m g f r x 0=1 := by
  unfold spliced
  split
  · exact top x hx
  next low =>
    have h : ∀ j, j≤m/128+1 → paths m j 0=1 := by
      intro j
      induction j with
      | zero => intro _; rw [recurrence m 0 0 (by omega) (by omega)]; simp [region]
      | succ j ih =>
        intro hj
        have op : region m (j+1) 0=true := by simp [region]; omega
        rw [recurrence m (j+1) 0 (by omega) (by omega),op]
        simp [ih (by omega)]
    rw [backEarly g m x 0 (by omega),if_neg (by omega : x+0≠m),h x (by omega),
      if_neg (by omega : x≠m)]

theorem mainCell (hm : 2^30≤m) (x y : Nat) (hx : x<m) (hy : y≤m)
    (pos : 0<y) (low : x<y+m/128+2) (nz : spliced m g f r x y ≠ 0) :
    spliced m g f r x y =
      (if x=0 then 0 else spliced m g f r (x-1) y) + spliced m g f r x (y-1) := by
  have small : spliced m g f r x y=back g m x y := by
    simp [spliced,Nat.not_le_of_lt low,Nat.ne_of_lt hx]
  rw [small] at nz ⊢
  have inside : x≤y+m/128 := by
    apply Nat.le_of_not_gt
    intro h
    exact nz (backOff g m x y (by omega) hy (by simp only [region,decide_eq_false_iff_not]; omega))
  have t := routeTally (m+1) (gateMask g m) x (by omega) y (by omega)
  change back g m x y = if gateMask g m x y then
    (if x=0 then (if y=0 then 1 else 0) else back g m (x-1) y) +
    (if y=0 then 0 else back g m x (y-1)) else 0 at t
  rw [if_neg (by omega : y≠0),if_neg (by omega : y≠0)] at t
  split at t
  · simpa [spliced,show ¬y+m/128+2≤x-1 by omega,show ¬y-1+m/128+2≤x by omega,
      show x-1≠m by omega,show x≠m by omega] using t
  · contradiction

theorem fineCell (steps : ∀ j, j<m → Step (f j) (f (j+1)))
    (safe : ∀ j, j≤m → Safe (m/128) j (f j))
    (x y : Nat) (hx : x≤m) (hy : y≤m) (pos : 0<y) (high : y+m/128+2≤x)
    (nz : spliced m g f r x y ≠ 0) :
    spliced m g f r x y =
      (if x=0 then 0 else spliced m g f r (x-1) y) + spliced m g f r x (y-1) := by
  have left : spliced m g f r (x-1) y = f (x-1) y := by
    unfold spliced
    split
    · rfl
    next h =>
      have off : region m (x-1) y=false := by simp only [region,decide_eq_false_iff_not]; omega
      rw [backOff g m (x-1) y (by omega) hy off,if_neg (by omega : x-1≠m),
        safe (x-1) (by omega) y pos (by omega)]
  have t := (steps (x-1) (by omega)).2 y pos
  rw [show x-1+1=x by omega] at t
  rw [if_neg (by omega : x≠0),left]
  simp only [spliced,if_pos high,if_pos (show y-1+m/128+2≤x by omega)] at nz ⊢
  exact t.resolve_left nz

theorem exitCell (hm : 2^30≤m) (out : f m (m-m/128-2)=r)
    (g : Nat → Bool) (y : Nat) (hy : y≤m) (low : m<y+m/128+2) :
    spliced m g f r m y = spliced m g f r (m-1) y + spliced m g f r m (y-1) := by
  have op : region m m y=true := by simp [region]; omega
  have t := backStep g m m y (by omega) hy (by omega)
  rw [op,if_pos rfl,if_neg (by omega : m≠0),if_neg (by omega : y≠0)] at t
  have up : spliced m g f r m (y-1) = back g m m (y-1)+r := by
    unfold spliced
    split
    next h =>
      have off : region m m (y-1)=false := by simp only [region,decide_eq_false_iff_not]; omega
      rw [backOff g m m (y-1) (by omega) (by omega) off,
        show y-1=m-m/128-2 by omega,out,Nat.zero_add]
    · rw [if_pos rfl]
  rw [up]
  simp only [spliced,if_neg (Nat.not_le_of_lt low),
    if_neg (show ¬y+m/128+2≤m-1 by omega),if_neg (show m-1≠m by omega),
    if_true,Nat.add_zero,t]
  omega

theorem combined {m r : Nat} (hm : 2^30≤m) (g : Nat → Bool)
    (hr : r<radix 1024 ^ blocks m) : Attainable (m+1) (r+back g m m m) := by
  obtain ⟨f,steps,safe,top,out⟩ := fine hm hr
  let p := spliced m g f r
  refine ⟨fun x y => decide (p x y ≠ 0),p,?_,?_⟩
  · intro x hx y hy
    simp only [decide_eq_true_eq]
    by_cases zero : p x y=0
    · simp [zero]
    rw [if_pos zero]
    by_cases atTop : y=0
    · subst y
      have s : ∀ i, i≤m → p i 0=1 := supply hm top g
      rw [s x (by omega),s (x-1) (by omega)]
      simp
    rw [if_neg atTop,if_neg atTop]
    by_cases high : y+m/128+2≤x
    · exact fineCell steps safe x y (by omega) (by omega) (by omega) high zero
    by_cases last : x=m
    · subst x
      rw [if_neg (by omega : m≠0)]
      exact exitCell hm out g y (by omega) (by omega)
    exact mainCell hm x y (by omega) (by omega) (by omega) (by omega) zero
  · change spliced m g f r m m = _
    simp [spliced,show ¬m+m/128+2≤m by omega,Nat.add_comm (back g m m m) r]

theorem independent {m : Nat} (hm : 2^30≤m) : Join m := by
  intro k rep
  obtain ⟨r,g,hr,h⟩ := chooseGates rep
  change k=r+total (fun j => if g j then mid m j else 0) (m+1) at h
  rw [gatedLine] at h
  rw [h]
  exact combined hm g hr

theorem denseInterval {m : Nat} (hm : 2^30≤m) :
    ∀ k, k ≤ maximum (m+1) - binom (2*m) (m+m/128+1) → Attainable (m+1) k :=
  (needsJoin (D:=0) hm (by omega) (independent hm)).1

theorem densityOne (D : Nat) : ∃ N, ∀ n≥N, D * holes n ≤ maximum n := by
  refine ⟨2^30+32768*D+1,?_⟩
  intro n hn
  cases n with
  | zero => omega
  | succ m =>
    have hm : 2^30≤m := by omega
    exact (needsJoin hm (by omega : 32768*D≤m) (independent hm)).2

#print axioms combined
#print axioms independent
#print axioms denseInterval
#print axioms densityOne
end Grid.Density
