import Packing
namespace Grid

-- A block of 512 unconstrained steps at least doubles y-4.
-- k counts complete groups, r the steps into the next group.
def Progress (y k r : Nat) :=
  r < 512 ∧ (512+r)*2^k ≤ 512*(y-4)

theorem grow {y k r q : Nat} (p : Progress y k r)
    (hy : 1027 ≤ y) (eq : q=(y-4)/1023) :
    ∃ i j, 512*i+j=512*k+r+1 ∧ Progress (y+5*q-1) i j := by
  obtain ⟨small,lower⟩ := p
  have h := Nat.mul_le_mul_right (2^k) (show 512 ≤ 512+r by omega)
  have scale : 2^k ≤ y-4 := by omega
  have step : (512+r+1)*2^k ≤ 512*(y+5*q-1-4) := by
    rw [Nat.add_mul, Nat.one_mul]
    omega
  by_cases wrap : r+1=512
  · refine ⟨k+1,0,by omega,by decide,?_⟩
    rw [Nat.pow_succ]
    rw [show 512+r+1=1024 by omega] at step
    omega
  refine ⟨k,r+1,by omega,by omega,?_⟩
  simpa only [Nat.add_assoc] using step

def overhead (n : Nat) := 2064 + (512*(n.log2+1))*cost n

def Covered (n : Nat) : Prop :=
  ∃ C, 2^(2*n) ≤ C * 2^overhead n ∧ ∀ a, a<C → Attainable n a

theorem enough {n X y C l : Nat} (s : Stage n X y C) (p : Paid n X C l)
    (close : n ≤ X+1032) (few : l ≤ 512*(n.log2+1)) : Covered n := by
  refine ⟨C,?_,fun _ h => finish s h⟩
  have h := Nat.mul_le_mul_right (cost n) few
  calc
    2^(2*n) ≤ 2^(2*X+2064) := Nat.pow_le_pow_right (by decide) (by omega)
    _ = 2^(2*X)*2^2064 := Nat.pow_add _ _ _
    _ ≤ (C*2^(l*cost n))*2^2064 := Nat.mul_le_mul_right _ p
    _ = C*2^(l*cost n+2064) := by rw [Nat.pow_add, Nat.mul_assoc]
    _ ≤ C*2^overhead n := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right
      (by decide) (by unfold overhead; omega))

theorem fill {n X y C k r : Nat} (s : Stage n X y C) (p : Paid n X C (512*k+r))
    (g : Progress y k r) : Covered n := by
  have start := s.start
  have skew := s.skew
  have height := s.height
  have hw := s.width
  have few : 512*k+r+1 ≤ 512*(n.log2+1) := by
    obtain ⟨small,lower⟩ := g
    have t := Nat.mul_le_mul_right (2^k) (show 512 ≤ 512+r by omega)
    have lk : k ≤ n.log2 := (Nat.le_log2 (by omega : n≠0)).2 (by omega)
    omega
  let q := size n X y
  by_cases stop : q=0
  · apply enough s p _ (by omega)
    have h := (noStep.mp stop)
    by_cases h' : n ≤ X+1032
    · exact h'
    exact False.elim (h ⟨1,by decide,by omega,by omega,by omega⟩)
  have hq : 0<q := by omega
  have fit : q≤size n X y := Nat.le_refl _
  obtain ⟨_,a,b⟩ := (feasible hq).1 fit
  have s' := advance s hq fit
  have p' := pay p hq (by omega)
  by_cases free : q=(y-4)/1023
  · obtain ⟨i,j,he,progress⟩ := grow g start free
    rw [← he] at p'
    exact fill s' p' progress
  apply enough s' p' _ few
  unfold size at fit
  have top : q=min ((y-4)/1023) (min ((n-y)/5) ((n-X-3)/5)) := rfl
  omega
termination_by n-X
decreasing_by omega

-- No assumptions on a circuit or a hypothetical embedding.
theorem coverage (n : Nat) (hn : 1028 ≤ n) : Covered n := by
  apply fill (k:=0) (r:=0) (initial hn)
  · simp [Paid]
  · unfold Progress; constructor <;> decide

-- An explicit integer form of the first-gap lower bound.
theorem fullInterval (n k : Nat) (hn : 1028 ≤ n)
    (hk : k*2^overhead n < 4^n) : Attainable n k := by
  obtain ⟨C,b,h⟩ := coverage n hn
  rw [Nat.pow_mul] at b
  apply h
  apply Nat.lt_of_mul_lt_mul_left (a:=2^overhead n)
  rw [Nat.mul_comm _ k,Nat.mul_comm _ C]
  exact Nat.lt_of_lt_of_le hk b

#print axioms fullInterval
end Grid
