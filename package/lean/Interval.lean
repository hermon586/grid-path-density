import Capacity
import Boundary

namespace Grid.Density

-- Choose any subcollection of the listed weights and add a remainder below F.
def Rep (F : Nat) : List Nat → Nat → Prop
  | [], k => k<F
  | w::ws, k => Rep F ws k ∨ ∃ j, Rep F ws j ∧ k=j+w

def Filled (F : Nat) (ws : List Nat) := ∀ k, k<F+ws.sum → Rep F ws k

theorem addWeight {F w : Nat} {ws : List Nat} (h : Filled F ws) (fit : w≤F+ws.sum) :
    Filled F (w::ws) := by
  intro k hk
  rw [List.sum_cons] at hk
  rw [Rep]
  by_cases small : k < F+ws.sum
  · exact Or.inl (h k small)
  exact Or.inr ⟨k-w,h _ (by omega),by omega⟩

def ramp (w : Nat → Nat) (s : Nat) : Nat → List Nat
  | 0 => [w s]
  | i+1 => w (s+i+1) :: ramp w s i

theorem rampFilled {F s : Nat} {w : Nat → Nat} (first : w s≤F)
    (i : Nat) (step : ∀ j, s≤j → j<s+i → w (j+1)≤2*w j) :
    Filled F (ramp w s i) ∧ 2*w (s+i) ≤ F+(ramp w s i).sum := by
  induction i with
  | zero =>
    constructor
    · exact addWeight (ws:=[]) (fun _ hk => hk) first
    · simp [ramp]; omega
  | succ i ih =>
    obtain ⟨fill,cap⟩ := ih (fun j lo hi => step j lo (by omega))
    have fit := step (s+i) (by omega) (by omega)
    rw [ramp]
    exact ⟨addWeight fill (by omega),by rw [List.sum_cons,← Nat.add_assoc]; omega⟩

theorem prefixSum (xs ys : List Nat) : ys.sum ≤ (xs ++ ys).sum := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih => rw [List.cons_append,List.sum_cons]; omega

theorem extrasFilled {F : Nat} {ws : List Nat} (fill : Filled F ws) (extra : List Nat)
    (cap : ∀ w∈extra, w≤F+ws.sum) : Filled F (extra ++ ws) := by
  induction extra with
  | nil => exact fill
  | cons w xs ih =>
    have fit := cap w (by simp)
    have prev := ih (fun v hv => cap v (List.mem_cons_of_mem _ hv))
    exact addWeight prev (Nat.le_trans fit (Nat.add_le_add_left (prefixSum xs ws) F))

theorem binomStep {m j : Nat} (hj : j<m) :
    binom m (j+1)*(j+1)=binom m j*(m-j) := by
  let a := m-(j+1)
  have x := weight j a
  have y := weight a j
  rw [flipP (j+1) a,flipP j a,Nat.add_comm j a] at x
  unfold binom
  rw [show m-j=a+1 by unfold a; omega]
  exact x.trans y.symm

theorem ratio {m j : Nat} (hm : 2^30≤m) (lo : 3*m/7 ≤ j) (hi : j<m) :
    20*binom m (j+1) ≤ 27*binom m j := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos j)
  rw [Nat.mul_assoc,binomStep hi,Nat.mul_assoc,
    Nat.mul_left_comm 20,Nat.mul_left_comm 27]
  exact Nat.mul_le_mul_left _ (by omega)

def weights (m : Nat) (w : Nat → Nat) (extra : List Nat) :=
  extra ++ ramp w (3*m/7) (m/2 - 3*m/7)

theorem interval {m : Nat} (hm : 2^30≤m) {w : Nat → Nat} {extra : List Nat}
    (upper : ∀ j, 3*m/7 ≤ j → j≤m/2 → w j ≤ binom m j ^ 2)
    (lower : ∀ j, 3*m/7 ≤ j → j≤m/2 → 961 * binom m j ^ 2 ≤ 1024 * w j)
    (cap : ∀ x∈extra, x≤binom m (m/2)^2) :
    Filled (radix 1024 ^ blocks m) (weights m w extra) := by
  have first := Nat.le_trans (upper _ (Nat.le_refl _) (by omega)) (capacity hm)
  have step : ∀ j, 3*m/7 ≤ j → j<m/2 → w (j+1) ≤ 2*w j := by
    intro j lo hi
    have r := Nat.pow_le_pow_left (ratio hm lo (by omega)) 2
    rw [Nat.mul_pow,Nat.mul_pow] at r
    have a := upper (j+1) (by omega) (by omega)
    have b := lower j lo (by omega)
    omega
  obtain ⟨fill,z⟩ := rampFilled first (m/2-3*m/7) (fun j lo hi => step j lo (by omega))
  rw [show 3*m/7+(m/2-3*m/7)=m/2 by omega] at z
  apply extrasFilled fill
  intro x hx
  have u := cap x hx
  have v := lower (m/2) (by omega) (by omega)
  omega

-- Conditional on geometric input. The downstream modules prove the reflection
-- and board-separation steps.
theorem coverage {m : Nat} (hm : 2^30≤m) {w : Nat → Nat} {extra : List Nat}
    (upper : ∀ j, 3*m/7 ≤ j → j≤m/2 → w j ≤ binom m j ^ 2)
    (lower : ∀ j, 3*m/7 ≤ j → j≤m/2 → 961 * binom m j ^ 2 ≤ 1024 * w j)
    (cap : ∀ x∈extra, x≤binom m (m/2)^2)
    (mass : maximum (m+1) ≤ (weights m w extra).sum + binom (2*m) (m+m/128+1))
    (join : ∀ k, Rep (radix 1024 ^ blocks m) (weights m w extra) k → Attainable (m+1) k) :
    ∀ k, k ≤ maximum (m+1) - binom (2*m) (m+m/128+1) → Attainable (m+1) k := by
  intro k hk
  have pos := Nat.pow_pos (pPositive (5*1024-1) (5*1024-1)) (n:=blocks m)
  change 0 < radix 1024 ^ blocks m at pos
  exact join k (interval hm upper lower cap k (by omega))

#print axioms interval
#print axioms coverage
end Grid.Density
