import Interval

namespace Grid.Density

-- An integer tail estimate, weaker than the exponential one in the note.
theorem tailStep {N x b : Nat} (h : 2*(x+b+1) ≤ N) :
    (N+(2*b+1))*binom N x ≤ N*binom N (x+1) := by
  have e := binomStep (by omega : x<N)
  apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos x)
  rw [Nat.mul_assoc,Nat.mul_assoc N,e,Nat.mul_left_comm _ (binom N x),
    Nat.mul_left_comm N (binom N x)]
  apply Nat.mul_le_mul_left
  rw [Nat.add_mul]
  have a := Nat.mul_le_mul (by omega : 2*b+1 ≤ N-x-(x+1)) (by omega : x+1 ≤ N)
  rw [Nat.mul_comm _ N,Nat.mul_sub] at a
  simp only [Nat.succ_eq_add_one]
  have monotone := Nat.mul_le_mul_left N (by omega : x+1≤N-x)
  omega

theorem tailNat {N j : Nat} (hj : 2*j≤N) (b : Nat) (hb : b≤j) :
    (N+b*b)*binom N (j-b) ≤ N*binom N j := by
  induction b with
  | zero => simp
  | succ b ih =>
    let x := j-(b+1)
    have pos : 0<N := by omega
    have e := tailStep (by unfold x; omega : 2*(x+b+1)≤N)
    rw [show x+1=j-b by unfold x; omega] at e
    have mono : binom N x ≤ binom N (j-b) := by
      apply Nat.le_of_mul_le_mul_left _ pos
      exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)) e
    have a := Nat.add_le_add e (Nat.mul_le_mul_left (b*b) mono)
    rw [← Nat.add_mul,← Nat.add_mul,show N+(2*b+1)+b*b=N+(b+1)*(b+1) by
      rw [Nat.mul_add,Nat.add_mul,Nat.one_mul,Nat.mul_one]; omega] at a
    exact Nat.le_trans a (ih (by omega))

theorem reflectedSmall {m j : Nat} (hm : 2^30≤m) (lo : 3*m/7≤j) (hi : j≤m/2) :
    32*binom m (j-(m/128+1)) ≤ binom m j := by
  let b := m/128+1
  have big : 32*m ≤ b*b := by
    have a := Nat.mul_le_mul_left 32 (by unfold b; omega : m≤128*b)
    rw [← Nat.mul_assoc] at a
    exact Nat.le_trans a (Nat.mul_le_mul_right _ (by unfold b; omega))
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0<m)
  rw [← Nat.mul_assoc,Nat.mul_comm m 32]
  exact Nat.le_trans (Nat.mul_le_mul_right _ (by omega : 32*m≤m+b*b))
    (tailNat (by omega : 2*j≤m) b (by unfold b; omega))

theorem smallTail {m D : Nat} (hm : 2^30≤m) (large : 32768*D ≤ m) :
    D*binom (2*m) (m+m/128+1) ≤ maximum (m+1) := by
  let b := m/128+1
  have big : 2*m*D ≤ b*b := by
    have a := Nat.mul_le_mul (by unfold b; omega : m≤128*b) (Nat.le_refl (2*D))
    rw [show m*(2*D)=2*m*D by ac_rfl,show 128*b*(2*D)=256*D*b by
      rw [show 256=128*2 by rfl]; ac_rfl] at a
    exact Nat.le_trans a (Nat.mul_le_mul_right _ (by unfold b; omega))
  have e := tailNat (Nat.le_refl (2*m)) b (by unfold b; omega)
  have z : binom (2*m) (m+m/128+1) = binom (2*m) (m-b) := by
    unfold binom
    rw [flipP (2*m-(m+m/128+1)),show 2*m-(m-b)=m+m/128+1 by unfold b; omega,
      show 2*m-(m+m/128+1)=m-b by unfold b; omega]
  have eq : maximum (m+1)=binom (2*m) m := by
    unfold maximum binom
    rw [Nat.add_sub_cancel,show 2*m-m=m by omega]
  rw [eq,z]
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0<2*m)
  rw [← Nat.mul_assoc]
  exact Nat.le_trans (Nat.mul_le_mul_right _ (by omega : 2*m*D≤2*m+b*b)) e

-- Intermediate hypotheses. Reflection, Cut and Join supply every field.
structure Geometry (m : Nat) where
  w : Nat → Nat
  extra : List Nat
  upper : ∀ j, 3*m/7 ≤ j → j≤m/2 → w j ≤ binom m j ^ 2
  reflected : ∀ j, 3*m/7 ≤ j → j≤m/2 →
    (binom m j - binom m (j-(m/128+1)))^2 ≤ w j
  cap : ∀ x∈extra, x≤binom m (m/2)^2
  mass : maximum (m+1) ≤ (weights m w extra).sum + binom (2*m) (m+m/128+1)
  join : ∀ k, Rep (radix 1024 ^ blocks m) (weights m w extra) k → Attainable (m+1) k

theorem geometricInterval {m : Nat} (hm : 2^30≤m) (G : Geometry m) :
    ∀ k, k ≤ maximum (m+1) - binom (2*m) (m+m/128+1) → Attainable (m+1) k := by
  apply coverage hm G.upper _ G.cap G.mass G.join
  intro j lo hi
  have a := reflectedSmall hm lo hi
  have b := Nat.pow_le_pow_left (show 31*binom m j ≤
    32*(binom m j-binom m (j-(m/128+1))) by omega) 2
  rw [Nat.mul_pow,Nat.mul_pow] at b
  exact Nat.le_trans b (Nat.mul_le_mul_left _ (G.reflected j lo hi))

theorem densityFromGeometry {m D : Nat} (hm : 2^30≤m) (large : 32768*D≤m)
    (G : Geometry m) : D*holes (m+1) ≤ maximum (m+1) := by
  let last := maximum (m+1) - binom (2*m) (m+m/128+1)
  have lb : ∀ j, min j (last+1) ≤ tallySize (m+1) j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [tallySize]
      split
      · omega
      next bad =>
        have := Nat.lt_of_not_ge fun e => bad (geometricInterval hm G j e)
        unfold last at *
        omega
  have sup := lb (maximum (m+1)+1)
  apply Nat.le_trans _ (smallTail hm large)
  apply Nat.mul_le_mul_left
  unfold holes supportSize
  unfold last at sup
  omega

#print axioms smallTail
#print axioms geometricInterval
#print axioms densityFromGeometry
end Grid.Density
