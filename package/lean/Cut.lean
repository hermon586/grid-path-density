import Reflection

namespace Grid.Density

def total (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k+1 => total f k + f k

theorem sumJoin (xs ys : List Nat) : (xs++ys).sum = xs.sum + ys.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.cons_append,List.sum_cons,ih,Nat.add_assoc]

def rest (f : Nat → Nat) (s z k : Nat) :=
  (((List.range k).filter fun j => decide (j<s ∨ z<j)).map f).sum

theorem restStep (f : Nat → Nat) (s z k : Nat) :
    rest f s z (k+1) = rest f s z k + if k<s ∨ z<k then f k else 0 := by
  unfold rest
  rw [List.range_succ,List.filter_append,List.map_append,sumJoin]
  by_cases h : k<s ∨ z<k <;> simp [h]

theorem partitionSum (f : Nat → Nat) {s z k : Nat} (hs : s≤z) (hz : z<k) :
    total f k = rest f s z k + (ramp f s (z-s)).sum := by
  have before : ∀ i, i≤s → total f i = rest f s z i := by
    intro i
    induction i with
    | zero => simp [total,rest]
    | succ i ih =>
      intro hi
      rw [total,restStep,if_pos (by omega),ih (by omega)]
  have middle : ∀ d, s+d≤z →
      total f (s+d+1) = rest f s z (s+d+1) + (ramp f s d).sum := by
    intro d
    induction d with
    | zero =>
      intro _
      rw [Nat.add_zero,total,restStep,if_neg (by omega),before s (by omega)]
      simp [ramp]
    | succ d ih =>
      intro hd
      rw [total,restStep,if_neg (by omega),ramp,List.sum_cons,← Nat.add_assoc s,
        ih (by omega)]
      omega
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : z=k
    · subst k
      simpa only [show s+(z-s)=z by omega] using middle (z-s) (by omega)
    rw [total,restStep,if_pos (by omega),ih (by omega)]
    omega

def gateMask (g : Nat → Bool) (m : Nat) : Mask := fun x y =>
  region m x y && (if x+y=m then g x else true)

def back (g : Nat → Bool) (m x y : Nat) := (routes (gateMask g m) x y).length

-- Flow through the cells of a fixed layer. A reflected path counts suffixes.
def flow (g : Nat → Bool) (m d x : Nat) :=
  paths m x (d-x) * back g m (m-(d-x)) (m-x)

def across (g : Nat → Bool) (m d x : Nat) :=
  if x=0 then 0 else paths m (x-1) (d+1-x) * back g m (m-(d+1-x)) (m-x)

theorem symmetry {m x y : Nat} (hx : x≤m) (hy : y≤m) :
    region m (m-y) (m-x) = region m x y := by
  simp only [region]
  apply decide_eq_decide.mpr
  omega

theorem recurrence (m x y : Nat) (hx : x≤m) (hy : y≤m) :
    paths m x y =
      if region m x y then
        (if x=0 then (if y=0 then 1 else 0) else paths m (x-1) y) +
        (if y=0 then 0 else paths m x (y-1)) else 0 :=
  routeTally (m+1) (region m) x (by omega) y (by omega)

theorem backStep (g : Nat → Bool) (m x y : Nat) (hx : x≤m) (hy : y≤m) (late : m<x+y) :
    back g m x y = if region m x y then
      (if x=0 then (if y=0 then 1 else 0) else back g m (x-1) y) +
      (if y=0 then 0 else back g m x (y-1)) else 0 := by
  have h := routeTally (m+1) (gateMask g m) x (by omega) y (by omega)
  have e : gateMask g m x y = region m x y := by simp [gateMask,show x+y≠m by omega]
  rw [e] at h
  exact h

theorem backOff (g : Nat → Bool) (m x y : Nat) (hx : x≤m) (hy : y≤m)
    (off : region m x y = false) : back g m x y = 0 := by
  unfold back
  have h : gateMask g m x y=false := by simp [gateMask,off]
  have t := routeTally (m+1) (gateMask g m) x (by omega) y (by omega)
  rw [h] at t
  exact t

theorem flowStep (g : Nat → Bool) {m d x : Nat} (hd : d<m) (hx : x≤d) :
    flow g m (d+1) x + across g m d (x+1) = flow g m d x + across g m d x := by
  let y := d-x
  have hy : y<m := by unfold y; omega
  have e : d+1-x=y+1 := by unfold y; omega
  have a := recurrence m x (y+1) (by omega) (by omega)
  have b := backStep g m (m-y) (m-x) (by omega) (by omega) (by unfold y; omega)
  rw [symmetry (by omega) (by omega)] at b
  have p := recurrence m x y (by omega) (by omega)
  have q := backOff g m (m-(y+1)) (m-x) (by omega) (by omega)
  rw [symmetry (by omega) (by omega)] at q
  simp only [Nat.succ_ne_zero,if_false,Nat.add_sub_cancel,
    if_neg (show m-y≠0 by omega),if_neg (show m-x≠0 by omega),
    show m-y-1=m-(y+1) by omega,show m-x-1=m-(x+1) by omega] at a b
  unfold flow across
  rw [e,if_neg (show x+1≠0 by omega),Nat.add_sub_cancel,Nat.add_sub_add_right]
  change paths m x (y+1) * back g m (m-(y+1)) (m-x) +
    paths m x y * back g m (m-y) (m-(x+1)) =
    paths m x y * back g m (m-y) (m-x) + _
  cases u : region m x y <;> cases v : region m x (y+1) <;>
    simp only [u,v,Bool.false_eq_true,if_false,if_true] at a b p q
  all_goals
    try rw [show paths m x y=0 from p]
    try rw [show back g m (m-(y+1)) (m-x)=0 from q]
    rw [a,b]
    split <;> simp_all only [Nat.add_zero,Nat.zero_add,Nat.zero_mul,Nat.mul_zero,
      Nat.add_mul,Nat.mul_add,if_false,if_true] <;> omega

theorem layer (g : Nat → Bool) {m d : Nat} (hd : d<m) :
    total (flow g m (d+1)) (d+1+1) = total (flow g m d) (d+1) := by
  have telescoping : ∀ i, i≤d+1 →
      total (flow g m (d+1)) i + across g m d i = total (flow g m d) i := by
    intro i
    induction i with
    | zero => simp [total,across]
    | succ i ih =>
      intro hi
      have a := flowStep g hd (by omega : i≤d)
      have b := ih (by omega)
      rw [total,total.eq_2 (flow g m d)]
      omega
  have edge : flow g m (d+1) (d+1)=across g m d (d+1) := by
    simp only [flow,across,Nat.sub_self,Nat.sub_zero,Nat.succ_ne_zero,if_false,
      Nat.add_sub_cancel]
    have a := recurrence m (d+1) 0 (by omega) (by omega)
    have b := backOff g m m (m-(d+1)) (by omega) (by omega)
    have e := symmetry (m:=m) (x:=d+1) (y:=0) (by omega) (by omega)
    rw [Nat.sub_zero] at e
    rw [e] at b
    cases u : region m (d+1) 0
    · simp [u] at b
      simp [b]
    · simp [u] at a
      rw [a]
  rw [total,edge]
  exact telescoping _ (Nat.le_refl _)

theorem backEarly (g : Nat → Bool) (m x y : Nat) (early : x+y≤m) :
    back g m x y = if x+y=m then (if g x then paths m x y else 0) else paths m x y := by
  have step : ∀ j i, j+i≤m →
      (0<j → back g m (j-1) i = paths m (j-1) i) →
      (0<i → back g m j (i-1) = paths m j (i-1)) →
      back g m j i = if j+i=m then (if g j then paths m j i else 0) else paths m j i := by
    intro j i small left up
    have t := routeTally (m+1) (gateMask g m) j (by omega) i (by omega)
    change back g m j i = if gateMask g m j i then
      (if j=0 then (if i=0 then 1 else 0) else back g m (j-1) i) +
      (if i=0 then 0 else back g m j (i-1)) else 0 at t
    rw [t,recurrence m j i (by omega) (by omega)]
    have l : (if j=0 then (if i=0 then 1 else 0) else back g m (j-1) i) =
        (if j=0 then (if i=0 then 1 else 0) else paths m (j-1) i) := by
      split
      · rfl
      · exact left (by omega)
    have u : (if i=0 then 0 else back g m j (i-1)) =
        (if i=0 then 0 else paths m j (i-1)) := by
      split
      · rfl
      · exact up (by omega)
    rw [l,u]
    by_cases hit : j+i=m <;> cases h : g j <;> simp [gateMask,hit,h]
  induction x generalizing y with
  | zero =>
    induction y with
    | zero => exact step _ _ early (by omega) (by omega)
    | succ y ih =>
      apply step _ _ early (by omega)
      intro _
      simpa [show y≠m by omega] using ih (by omega)
  | succ x ih =>
    induction y with
    | zero =>
      apply step _ _ early _ (by omega)
      intro _
      simpa [show x≠m by omega] using ih 0 (by omega)
    | succ y prev =>
      apply step _ _ early
      · intro _
        simpa [show x+(y+1)≠m by omega] using ih (y+1) (by omega)
      · intro _
        simpa [show x+1+y≠m by omega] using prev (by omega)

theorem gatedLine (g : Nat → Bool) (m : Nat) :
    total (fun j => if g j then mid m j else 0) (m+1) = back g m m m := by
  have h : ∀ d, d≤m → total (flow g m d) (d+1) = back g m m m := by
    intro d
    induction d with
    | zero =>
      intro _
      have orig : paths m 0 0=1 := by rw [recurrence m 0 0 (by omega) (by omega)]; simp [region]
      simp [total,flow,orig]
    | succ d ih =>
      intro hd
      rw [layer g (by omega),ih (by omega)]
  have same : ∀ k, k≤m+1 → total (fun j => if g j then mid m j else 0) k = total (flow g m m) k := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      rw [total,total.eq_2 (flow g m m),ih (by omega)]
      simp only [mid,flow,show m-(m-k)=k by omega,Nat.pow_two]
      rw [backEarly g m k (m-k) (by omega),if_pos (by omega : k+(m-k)=m)]
      cases g k <;> simp
  exact (same _ (Nat.le_refl _)).trans (h _ (Nat.le_refl _))

theorem midline (m : Nat) : total (mid m) (m+1) = paths m m m := by
  have eq : gateMask (fun _ => true) m = region m := by funext x y; simp [gateMask]
  simpa [back,eq,paths] using gatedLine (fun _ => true) m

theorem cutExact (m : Nat) : paths m m m = (allWeights m).sum := by
  rw [← midline,partitionSum (s:=3*m/7) (z:=m/2) _ (by omega) (by omega)]
  unfold allWeights weights
  rw [sumJoin]
  rfl

theorem needsJoin {m D : Nat} (hm : 2^30≤m) (large : 32768*D≤m) (join : Join m) :
    (∀ k, k ≤ maximum (m+1) - binom (2*m) (m+m/128+1) → Attainable (m+1) k) ∧
    D*holes (m+1) ≤ maximum (m+1) :=
  densityReduction hm large (Nat.le_of_eq (cutExact m)) join

#print axioms gatedLine
#print axioms cutExact
#print axioms needsJoin
end Grid.Density
