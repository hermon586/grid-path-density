import Density

namespace Grid.Density

-- Upper bound on the paths lost by a board open on x−y < b.
def mirror (b x y : Nat) := if x<b then 0 else P (x-b) (y+b)

theorem mirrorStep (b x y : Nat) :
    mirror b (x+1) (y+1) = mirror b x (y+1) + mirror b (x+1) y := by
  by_cases low : x+1<b
  · simp [mirror,low,show x<b by omega]
  by_cases eq : x+1=b
  · simp [mirror,eq,show x<b by omega,P.eq_1]
  simp only [mirror,if_neg low,if_neg (show ¬x<b by omega)]
  rw [show x+1-b=x-b+1 by omega,show y+1+b=y+b+1 by omega,P.eq_3]

theorem mirrorBound {n b : Nat} {u : Mask} {p} (t : Tally n u p) (pos : 0<b)
    (band : ∀ x y, x<n → y<n → x<y+b → u x y=true)
    (x y : Nat) (hx : x<n) (hy : y<n) (he : x≤y+b) :
    P x y ≤ p x y + mirror b x y := by
  induction x generalizing y with
  | zero =>
    induction y with
    | zero =>
      rw [t 0 hx 0 hy,band 0 0 hx hy (by omega),P.eq_1]
      simp
    | succ y ih =>
      have z := ih (by omega) (by omega)
      rw [t 0 hx (y+1) hy,band 0 (y+1) hx hy (by omega)]
      simp [mirror,pos,P.eq_1] at z ⊢
      exact z
  | succ x ih =>
    induction y with
    | zero =>
      by_cases hit : x+1=b
      · simp [mirror,hit,flipP b 0,P.eq_1]
      have z := ih 0 (by omega) hy (by omega)
      rw [t (x+1) hx 0 hy,band (x+1) 0 hx hy (by omega)]
      simp [mirror,show x<b by omega,show x+1<b by omega,flipP x 0,P.eq_1,P.eq_2] at z ⊢
      exact z
    | succ y prev =>
      by_cases hit : x+1=y+1+b
      · rw [hit,mirror,if_neg (by omega),Nat.add_sub_cancel,flipP (y+1+b) (y+1)]
        omega
      have a := ih (y+1) (by omega) hy (by omega)
      have d := prev (by omega) (by omega)
      rw [P.eq_3,mirrorStep,t (x+1) hx (y+1) hy,band (x+1) (y+1) hx hy (by omega)]
      simp only [if_true,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel]
      omega

def region (m : Nat) : Mask := fun x y =>
  decide (x≤y+m/128 ∨ (x=m/128+1 ∧ y=0) ∨ (x=m ∧ y=m-(m/128+1)))

def paths (m x y : Nat) := (routes (region m) x y).length
def mid (m j : Nat) := paths m j (m-j) ^ 2

theorem bandBound {m x y : Nat} (hx : x≤m) (hy : y≤m) (h : x≤y) (lo : m/128+1≤x) :
    P x y ≤ paths m x y + P (x-(m/128+1)) (y+(m/128+1)) := by
  have z := mirrorBound (routeTally (m+1) (region m)) (Nat.succ_pos (m/128))
    (fun j i _ _ le => by simp only [region,decide_eq_true_eq]; omega) x y
    (by omega) (by omega) (by omega)
  rwa [mirror,if_neg (by omega)] at z

theorem bandMass {m : Nat} (hm : 2^30≤m) :
    maximum (m+1) ≤ paths m m m + binom (2*m) (m+m/128+1) := by
  have z := bandBound (m:=m) (Nat.le_refl m) (Nat.le_refl m) (Nat.le_refl m) (by omega)
  unfold maximum binom
  rw [Nat.add_sub_cancel,show 2*m-(m+m/128+1)=m-(m/128+1) by omega, Nat.add_assoc m]
  exact z

theorem midUpper {m j : Nat} (h : j≤m) : mid m j ≤ binom m j ^ 2 := by
  unfold mid binom
  rw [flipP]
  exact Nat.pow_le_pow_left (tallyLe (routeTally (m+1) (region m)) j (m-j)
    (by omega) (by omega)) _

theorem midLower {m j : Nat} (hm : 2^30≤m) (lo : 3*m/7≤j) (hi : j≤m/2) :
    (binom m j - binom m (j-(m/128+1)))^2 ≤ mid m j := by
  have z := bandBound (m:=m) (x:=j) (y:=m-j) (by omega) (by omega) (by omega) (by omega)
  unfold mid binom
  apply Nat.pow_le_pow_left
  rw [flipP (m-j) j,flipP (m-(j-(m/128+1))),
    show m-(j-(m/128+1))=m-j+(m/128+1) by omega]
  omega

theorem peak {m j : Nat} (hm : 0<m) (hj : j≤m) : binom m j ≤ binom m (m/2) := by
  have left : ∀ i, i≤m/2 → binom m i ≤ binom m (m/2) := by
    intro i hi
    have h := tailNat (by omega : 2*(m/2)≤m) (m/2-i) (by omega)
    rw [show m/2-(m/2-i)=i by omega] at h
    apply Nat.le_of_mul_le_mul_left _ hm
    exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)) h
  by_cases side : j≤m/2
  · exact left _ side
  have e : binom m j = binom m (m-j) := by
    unfold binom
    rw [flipP (m-j) j,show m-(m-j)=j by omega]
  rw [e]
  exact left _ (by omega)

def remaining (m : Nat) :=
  ((List.range (m+1)).filter fun j => decide (j<3*m/7 ∨ m/2<j)).map (mid m)

def allWeights (m : Nat) := weights m (mid m) (remaining m)

-- The two steps proved in Cut and Join: midline decomposition and the independent
-- realization of every subset plus remainder on one square.
def Cut (m : Nat) := paths m m m ≤ (allWeights m).sum
def Join (m : Nat) :=
  ∀ k, Rep (radix 1024 ^ blocks m) (allWeights m) k → Attainable (m+1) k

def fromCut {m : Nat} (hm : 2^30≤m) (cut : Cut m) (join : Join m) : Geometry m where
  w := mid m
  extra := remaining m
  upper := fun _ _ hi => midUpper (by omega)
  reflected := fun _ lo hi => midLower hm lo hi
  cap := by
    intro x hx
    obtain ⟨j,mem,rfl⟩ := List.mem_map.mp hx
    have hj := List.mem_range.mp (List.mem_filter.mp mem).1
    exact Nat.le_trans (midUpper (by omega)) (Nat.pow_le_pow_left (peak (by omega) (by omega)) 2)
  mass := Nat.le_trans (bandMass hm) (Nat.add_le_add_right cut _)
  join := join

theorem densityReduction {m D : Nat} (hm : 2^30≤m) (large : 32768*D≤m)
    (cut : Cut m) (join : Join m) :
    (∀ k, k ≤ maximum (m+1) - binom (2*m) (m+m/128+1) → Attainable (m+1) k) ∧
    D*holes (m+1) ≤ maximum (m+1) :=
  ⟨geometricInterval hm (fromCut hm cut join),densityFromGeometry hm large (fromCut hm cut join)⟩

#print axioms mirrorBound
#print axioms bandMass
#print axioms densityReduction
end Grid.Density
