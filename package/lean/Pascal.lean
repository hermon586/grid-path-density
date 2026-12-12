import Std
namespace Grid

-- Path counts across a fully open rectangle with a right steps and b down steps.
def P : Nat → Nat → Nat
  | 0, _ => 1
  | _+1, 0 => 1
  | a+1, b+1 => P a (b+1) + P (a+1) b

theorem flipP (a b : Nat) : P a b = P b a := by
  induction a generalizing b with
  | zero => cases b <;> simp [P]
  | succ a ih =>
    induction b with
    | zero => simp [P]
    | succ b inner =>
      conv => lhs; rw [P]
      conv => rhs; rw [P]
      rw [ih (b+1), inner, Nat.add_comm]

theorem weight (a b : Nat) : P (a+1) b * (a+1) = P a b * (a+b+1) := by
  cases b with
  | zero => rw [P, flipP a 0, P]
  | succ b =>
    have u := weight a b
    have v := weight b a
    rw [flipP (b+1) a,flipP b a,Nat.add_comm b a] at v
    rw [P,Nat.add_mul,u,← v,← Nat.mul_add]
    congr 1
    omega
termination_by a+b

theorem doubleP (k : Nat) : P (k+1) (k+1) = 2*P (k+1) k := by
  rw [P, flipP k (k+1)]
  omega

theorem central (k : Nat) : 4^k ≤ (2*k+1)*P k k := by
  induction k with
  | zero => simp [P]
  | succ k ih =>
    have e : (k+1)*P (k+1) (k+1) = 2*((2*k+1)*P k k) := by
      rw [doubleP, Nat.mul_left_comm, Nat.mul_comm (k+1),weight,
        Nat.mul_comm (P k k),show k+k+1=2*k+1 by omega]
    apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos k)
    calc
      _ = (4*(k+1))*4^k := by rw [Nat.pow_succ,Nat.mul_comm (4^k),← Nat.mul_assoc,Nat.mul_comm (k+1)]
      _ ≤ (4*(k+1))*((2*k+1)*P k k) := Nat.mul_le_mul_left _ ih
      _ ≤ ((2*(k+1)+1)*2)*((2*k+1)*P k k) := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by rw [Nat.mul_assoc,← e,Nat.mul_left_comm]

theorem rectBound (a b : Nat) : P a b ≤ 2^(a+b) := by
  induction a generalizing b with
  | zero => rw [P]; exact Nat.pow_pos (by decide)
  | succ a ih =>
    induction b with
    | zero => rw [P]; exact Nat.pow_pos (by decide)
    | succ b inner =>
      have h := ih (b+1)
      rw [show a+(b+1)=a+1+b by omega] at h
      rw [P,show a+1+(b+1)=a+1+b+1 by omega,Nat.pow_succ]
      omega

def radix (q : Nat) := P (5*q-1) (5*q-1)

theorem digitFits (q : Nat) : radix q ≤ 1024^q := by
  apply Nat.le_trans (rectBound _ _)
  rw [show 1024=2^10 by decide,← Nat.pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem radixBound {q : Nat} (h : q>0) : 2^(10*q) ≤ 40*q*radix q := by
  have p := central (5*q-1)
  rw [show 10*q=2*(5*q-1)+2 by omega,Nat.pow_add,Nat.pow_mul]
  change 4^(5*q-1)*4 ≤ _
  apply Nat.le_trans (Nat.mul_le_mul_right 4 p)
  rw [Nat.mul_comm _ 4,← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (by omega)
end Grid
