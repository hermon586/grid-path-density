import Bound
namespace Grid

def IsGap (n g : Nat) : Prop :=
  ¬ Attainable n g ∧ ∀ a, a < g → Attainable n a

-- Upper bound for an arbitrary Boolean mask, not just a constructed one.
theorem tallyLe {n : Nat} {mask p} (t : Tally n mask p) (j i : Nat)
    (hj : j<n) (hi : i<n) : p j i ≤ P j i := by
  induction j generalizing i with
  | zero =>
    induction i with
    | zero => rw [t 0 hj 0 hi,P]; split <;> simp
    | succ i ih =>
      have h := ih (by omega)
      rw [t 0 hj (i+1) hi,P]
      rw [P] at h
      split <;> simp <;> omega
  | succ j ih =>
    induction i with
    | zero =>
      have h := ih 0 (by omega) hi
      rw [t (j+1) hj 0 hi,P]
      rw [flipP j 0,P] at h
      split <;> simp <;> omega
    | succ i inner =>
      have a := ih (i+1) (by omega) hi
      have b := inner (by omega)
      rw [t (j+1) hj (i+1) hi,P]
      split <;> simp <;> omega

theorem ceiling {n k : Nat} (hn : 0<n) (h : Attainable n k) : k < 4^n := by
  obtain ⟨mask,p,t,rfl⟩ := h
  apply Nat.lt_of_le_of_lt (tallyLe t _ _ (by omega) (by omega))
  apply Nat.lt_of_le_of_lt (rectBound _ _)
  rw [show 4=2^2 by rfl,← Nat.pow_mul]
  exact Nat.pow_lt_pow_of_lt (by decide) (by omega)

theorem gapExists {n : Nat} (hn : 0<n) : ∃ g, IsGap n g := by
  suffices ∀ k, ¬Attainable n k → ∃ g, IsGap n g by
    exact this (4^n) (fun h => Nat.lt_irrefl _ (ceiling hn h))
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro bad
    by_cases h : ∃ a, a<k ∧ ¬Attainable n a
    · obtain ⟨a,l,contra⟩ := h
      exact ih a l contra
    exact ⟨k,bad,fun a ha => Classical.byContradiction (fun c => h ⟨a,ha,c⟩)⟩

theorem gapBounds {n g : Nat} (hn : 1028 ≤ n) (hg : IsGap n g) :
    4^n ≤ g * 2^overhead n ∧ g ≤ 4^n := by
  constructor
  · exact Nat.le_of_not_gt fun h => hg.1 (fullInterval n g hn h)
  · exact Nat.le_of_not_gt fun h => Nat.lt_irrefl _ (ceiling (by omega) (hg.2 _ h))

-- An explicit quadratic envelope for the logarithmic overhead.
def H (k : Nat) := 2064 + 512*(k+2)*(k+14)

theorem envelope {n k : Nat} (h : n.log2 ≤ k+1) : overhead n ≤ H k := by
  unfold overhead cost H
  have a : n.log2+13 ≤ k+14 := by omega
  exact Nat.add_le_add_left (Nat.mul_le_mul (Nat.mul_le_mul_left 512 (by omega)) a) _

theorem dominates (k : Nat) (hk : 32 ≤ k) : 4 * H k ≤ 2^k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hit : k+1=32
    · rw [hit]; decide
    have prev := ih (by omega)
    have step : H (k+1) ≤ 2*H k := by
      unfold H
      simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one, Nat.mul_assoc]
      omega
    rw [Nat.pow_succ]
    omega

-- For any prescribed precision D, D times the overhead is eventually at most n.
theorem sublinear (D n : Nat) (hn : 2^(2*(D+32)) ≤ n) : D * overhead n ≤ n := by
  have hn0 : n≠0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) hn)
  have big := (Nat.le_log2 hn0).2 hn
  let r := n.log2/2
  have r0 : D+32 ≤ r := by unfold r; omega
  have d : D ≤ 2^r := Nat.le_trans (by omega : D≤r) (Nat.le_of_lt Nat.lt_two_pow_self)
  have b : overhead n ≤ 4*H r := by
    have a : n.log2 ≤ 2*r+1 := by unfold r; omega
    have m := Nat.mul_le_mul (Nat.mul_le_mul_left 512 (show n.log2+1 ≤ 2*(r+2) by omega))
      (show n.log2+13 ≤ 2*(r+14) by omega)
    have eq : 512*(2*(r+2))*(2*(r+14)) = 4*(512*(r+2)*(r+14)) := by
      rw [show 4=2*2 by rfl]; ac_rfl
    rw [eq] at m
    unfold overhead cost H
    omega
  apply Nat.le_trans (Nat.mul_le_mul d (Nat.le_trans b (dominates r (by omega))))
  rw [← Nat.pow_add]
  exact (Nat.le_log2 hn0).1 (by unfold r; omega)

-- Squeeze the binary logarithm per side between 2 - 1/D and 2.
theorem rate {n g D : Nat} (hD : D>0) (hn : 2^(2*(D+32)) ≤ n) (hg : IsGap n g) :
    2^((2*D-1)*n) ≤ g^D ∧ g^D ≤ 2^((2*D)*n) := by
  have big : 1028 ≤ n := Nat.le_trans (by decide : 1028 ≤ 2^11)
    (Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) hn)
  obtain ⟨l,u⟩ := gapBounds big hg
  have base : (4^n)^D = 2^((2*D)*n) := by
    rw [show 4=2^2 by rfl,← Nat.pow_mul,← Nat.pow_mul,Nat.mul_right_comm,Nat.mul_assoc]
  constructor
  · have a := Nat.pow_le_pow_left l D
    rw [base,Nat.mul_pow,← Nat.pow_mul,Nat.mul_comm (overhead n)] at a
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (by decide : 0<2) (n:=n))
    rw [← Nat.pow_add,show (2*D-1)*n+n=(2*D)*n by
      rw [← Nat.succ_mul,show (2*D-1).succ=2*D by omega]]
    exact Nat.le_trans a (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (sublinear D n hn)))
  · rw [← base]
    exact Nat.pow_le_pow_left u D

-- If K has m base-four digits, the sufficient side exceeds m by
-- at most an explicit quadratic in floor(log2 m).
theorem inverse {K m : Nat} (hm : 2^32 ≤ m)
    (lo : 4^(m-1) ≤ K) (hi : K < 4^m) :
    (∀ n, 0<n → Attainable n K → m ≤ n) ∧
    ∀ a, a ≤ K → Attainable (m+H m.log2) a := by
  constructor
  · intro n hn ok
    have h := (Nat.pow_lt_pow_iff_right (by decide : 1<4)).1
      (Nat.lt_of_le_of_lt lo (ceiling hn ok))
    omega
  intro a ha
  let n := m+H m.log2
  have h0 : m≠0 := by omega
  have h1 := dominates m.log2 ((Nat.le_log2 h0).2 hm)
  have h2 := Nat.log2_self_le h0
  have h3 : n.log2 ≤ m.log2+1 := by
    apply Nat.le_of_lt_succ
    apply (Nat.log2_lt (by unfold n; omega : n≠0)).2
    rw [Nat.pow_succ]
    have hm' := Nat.lt_log2_self (n:=m)
    unfold n
    omega
  apply fullInterval n a (by unfold n; omega)
  have h4 : 2^overhead n ≤ 4^(H m.log2) := by
    rw [show 4=2^2 by rfl,← Nat.pow_mul]
    have := envelope h3
    exact Nat.pow_le_pow_right (by decide) (by omega)
  unfold n
  rw [Nat.pow_add]
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul ha h4)
    (Nat.mul_lt_mul_of_pos_right hi (Nat.pow_pos (by decide)))

open Classical in
noncomputable def tallySize (n : Nat) : Nat → Nat
  | 0 => 0
  | j+1 => tallySize n j + if Attainable n j then 1 else 0

def maximum (n : Nat) := P (n-1) (n-1)
noncomputable def supportSize (n : Nat) := tallySize n (maximum n+1)

theorem supportBounds {n g : Nat} (hn : 0<n) (hg : IsGap n g) :
    g ≤ supportSize n ∧ supportSize n ≤ 4^n := by
  have bound : g ≤ maximum n + 1 := by
    apply Nat.le_of_not_gt
    intro h
    obtain ⟨mask,p,t,e⟩ := hg.2 _ h
    have z := tallyLe t (n-1) (n-1) (by omega) (by omega)
    unfold maximum at e
    omega
  have count : ∀ j, min g j ≤ tallySize n j ∧ tallySize n j ≤ j := by
    intro j
    induction j with
    | zero => simp [tallySize]
    | succ j ih =>
      rw [tallySize]
      split
      · omega
      · next bad =>
        have h : g ≤ j := Nat.le_of_not_gt fun e => bad (hg.2 _ e)
        omega
  have t := count (maximum n + 1)
  have mx : maximum n < 4^n := by
    apply Nat.lt_of_le_of_lt (rectBound _ _)
    rw [show 4=2^2 by rfl, ← Nat.pow_mul]
    exact Nat.pow_lt_pow_of_lt (by decide) (by omega)
  unfold supportSize
  omega

#print axioms gapExists
#print axioms gapBounds
#print axioms rate
#print axioms inverse
#print axioms supportBounds
end Grid
