import Counts

namespace Grid.Density

-- The contribution of any single term of (4+3)^(a+b).
theorem weighted (a b : Nat) : P a b * (4^a * 3^b) ≤ 7^(a+b) := by
  induction a generalizing b with
  | zero =>
    simp only [P.eq_1,Nat.pow_zero,Nat.one_mul,Nat.zero_add]
    exact Nat.pow_le_pow_left (by decide) b
  | succ a ih =>
    induction b with
    | zero =>
      simp only [P.eq_2,Nat.pow_zero,Nat.mul_one,Nat.one_mul,Nat.add_zero]
      exact Nat.pow_le_pow_left (by decide) _
    | succ b prev =>
      have l := Nat.mul_le_mul_right 4 (ih (b+1))
      have r := Nat.mul_le_mul_right 3 prev
      rw [show a+1+b=a+(b+1) by omega] at r
      rw [P.eq_3,Nat.add_mul,show a+1+(b+1)=a+(b+1)+1 by omega,Nat.pow_succ 7]
      have e : 4^(a+1)*3^(b+1)=4^a*3^(b+1)*4 := by rw [Nat.pow_succ 4]; ac_rfl
      have f : 4^(a+1)*3^(b+1)=4^(a+1)*3^b*3 := by rw [Nat.pow_succ 3,Nat.mul_assoc]
      rw [Nat.mul_assoc (P a (b+1)) _ 4,← e] at l
      rw [Nat.mul_assoc (P (a+1) b) _ 3,← f] at r
      omega

theorem entropy (m : Nat) : (binom m (3*m/7)^2)^35 ≤ 2^(69*m) := by
  let s := 3*m/7
  have le : 70*s ≤ 30*m := by unfold s; omega
  let k := 30*m-70*s
  have pad : 4^(40*m)*3^(30*m) ≤ (4^(m-s)*3^s)^70 := by
    rw [Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul,
      show (m-s)*70=40*m+k by unfold k; omega,show 30*m= s*70+k by unfold k; omega,
      Nat.pow_add 3,Nat.pow_add 4]
    have q := Nat.mul_le_mul_left (4^(40*m)*3^(s*70)) (Nat.pow_le_pow_left (by decide : 3≤4) k)
    rw [← Nat.mul_assoc, Nat.mul_right_comm (4^(40*m)) (4^k)]
    exact q
  have u := Nat.pow_le_pow_left (weighted (m-s) s) 70
  rw [Nat.mul_pow,show m-s+s=m by omega,← Nat.pow_mul,Nat.mul_comm m 70,Nat.pow_mul] at u
  have v := Nat.pow_le_pow_left (by decide : 7^70 ≤ 2^69 * (4^40 * 3^30)) m
  rw [Nat.mul_pow,Nat.mul_pow,← Nat.pow_mul 2,← Nat.pow_mul 4,← Nat.pow_mul 3] at v
  rw [← Nat.pow_mul]
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (Nat.pow_pos (by decide : 0<4) (n:=40*m))
    (Nat.pow_pos (by decide : 0<3) (n:=30*m)))
  exact Nat.le_trans (Nat.mul_le_mul_left _ pad) (Nat.le_trans u v)

def blocks (m : Nat) := (m - (m/128 + 1047556 + 5120 + 3))/5123

theorem packing {m : Nat} (hm : 2^30≤m) :
    99*m ≤ 100*(5123*blocks m) ∧ 69*m ≤ (10224*blocks m)*35 ∧
    m/128 + 1047556 + 5120 + 3 + 5123*blocks m ≤ m := by
  unfold blocks
  omega

set_option exponentiation.threshold 11000 in
theorem capacity {m : Nat} (hm : 2^30≤m) :
    binom m (3*m/7)^2 ≤ radix 1024 ^ blocks m := by
  have base : 2^10224 ≤ radix 1024 := by
    have h := radixBound (by decide : 0<1024)
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by decide : 0<2) (n:=16))
    rw [← Nat.pow_add]
    exact Nat.le_trans h (Nat.mul_le_mul_right _ (by decide))
  have z := Nat.pow_le_pow_left base (blocks m)
  rw [← Nat.pow_mul] at z
  apply Nat.le_of_not_gt
  intro bad
  have h := Nat.pow_lt_pow_left bad (by decide : 35≠0)
  have a := Nat.pow_le_pow_left z 35
  rw [← Nat.pow_mul] at a
  exact Nat.not_le_of_gt h (Nat.le_trans (entropy m)
    (Nat.le_trans (Nat.pow_le_pow_right (by decide) (packing hm).2.1) a))

#print axioms capacity
end Grid.Density
