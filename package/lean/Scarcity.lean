import Holes

namespace Grid

-- Integer version of C(x+d,d) ≥ ((x+d)/d)^d for d>0.
theorem powBinom (x d B : Nat) (h : B*d ≤ x+d) : B^d ≤ P x d := by
  induction d with
  | zero => rw [flipP,P.eq_1,Nat.pow_zero]; exact Nat.le_refl _
  | succ d ih =>
    have prev : B*d ≤ x+d := by
      rw [Nat.mul_succ] at h
      by_cases z : B=0
      · simp [z]
      omega
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos d)
    rw [Nat.pow_succ,Nat.mul_assoc,flipP x (d+1),weight,flipP d x,Nat.add_comm d x]
    exact Nat.mul_le_mul (ih prev) h

theorem amplified {m d : Nat} (pos : 0<d) (room : 2^(d+2)*d ≤ m) :
    2^(d*(d+1)) ≤ holes (m+1) := by
  have hd : d≤m := Nat.le_trans (Nat.le_mul_of_pos_left d (Nat.pow_pos (by decide))) room
  have bin : 2^(d*(d+1)) * 2 ≤ binom m d := by
    calc
      _ = 2^(d*(d+1)+1) := (Nat.pow_succ _ _).symm
      _ ≤ 2^((d+2)*d) := by
        apply Nat.pow_le_pow_right (by decide)
        rw [Nat.mul_comm (d+2),Nat.mul_succ d (d+1)]
        omega
      _ = (2^(d+2))^d := Nat.pow_mul _ _ _
      _ ≤ _ := powBinom (m-d) d _ (by omega)
  have z := missingBound hd
  omega

-- log2 is rounded down. The extra three bits provide room for the factor two.
def depth (L : Nat) := L - (L.log2 + 3)

theorem explicitHoles {n : Nat} (pos : 0 < depth n.log2) :
    2^(depth n.log2 * (depth n.log2 + 1)) ≤ holes n := by
  cases n with
  | zero => simp [depth,Nat.log2_zero] at pos
  | succ m =>
    apply amplified pos
    let L := (m+1).log2
    have eq : depth L + 2 + (L.log2+1) = L := by
      change 0 < depth L at pos
      unfold depth at *
      omega
    have step : 2^(depth L+2)*depth L < m+1 := by
      calc
        _ < 2^(depth L+2)*2^(L.log2+1) :=
          Nat.mul_lt_mul_of_pos_left (Nat.lt_of_le_of_lt (Nat.sub_le _ _) Nat.lt_log2_self)
            (Nat.pow_pos (by decide))
        _ = 2^L := by rw [← Nat.pow_add,eq]
        _ ≤ m+1 := Nat.log2_self_le (by omega)
    exact Nat.le_of_lt_succ step

-- If 2De ≤ A, shortening each side of an A by A square by e
-- removes at most a fraction 1/D of its area.
theorem squareEstimate {A d e D : Nat} (eq : A = d+e) (small : 2*D*e ≤ A) :
    (D-1)*(A*A) ≤ D*(d*d) := by
  have area : A*A ≤ d*d + 2*e*A := by
    rw [eq]
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc,Nat.mul_comm e d]
    omega
  have charge : D*(2*e*A) ≤ A*A := by
    rw [show D*(2*e*A)=2*D*e*A by ac_rfl]
    exact Nat.mul_le_mul_right A small
  have budget := Nat.mul_le_mul_left D area
  rw [Nat.mul_add] at budget
  rw [Nat.sub_mul,Nat.one_mul]
  omega

-- Arbitrarily close to coefficient one from below, with no real arithmetic.
theorem holesRate {n D : Nat} (hD : 0<D) (hn : 2^(2*(2*D+32)) ≤ n.log2) :
    2^((D-1)*((n.log2+1)*(n.log2+1))) ≤ (holes n)^D := by
  let L := n.log2
  let e := L.log2+4
  have small : 2*D*e ≤ L := by
    apply Nat.le_trans _ (sublinear (2*D) L hn)
    apply Nat.mul_le_mul_left
    have z := Nat.le_mul_of_pos_left (cost L) (by omega : 0<512*(L.log2+1))
    unfold overhead e cost at *
    omega
  have strict : e < L+1 := by
    have := Nat.le_mul_of_pos_left e (by omega : 0<2*D)
    omega
  have pos : 0 < depth L := by unfold depth; unfold e at strict; omega
  have eq : L+1 = depth L + e := by unfold depth; unfold e at *; omega
  have z := squareEstimate (D:=D) eq (by omega)
  apply Nat.le_trans _ (Nat.pow_le_pow_left (explicitHoles (n:=n) pos) D)
  rw [← Nat.pow_mul,Nat.mul_comm _ D]
  exact Nat.pow_le_pow_right (by decide)
    (Nat.le_trans z (Nat.mul_le_mul_left D (Nat.mul_le_mul_left _ (Nat.le_succ _))))

theorem superPolynomial (p : Nat) : ∃ N, ∀ n ≥ N, n^p < holes n := by
  let K := 2^(2*(2*2+32)) + 2*p
  refine ⟨2^K, ?_⟩
  intro n hn
  have nz : n ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) hn)
  have big := (Nat.le_log2 nz).mpr hn
  unfold K at big
  have z := holesRate (D:=2) (n:=n) (by decide) (by omega)
  rw [show 2-1=1 by rfl,Nat.one_mul] at z
  have strict : (n^p)^2 < (holes n)^2 := by
    apply Nat.lt_of_lt_of_le _ z
    rw [← Nat.pow_mul]
    apply Nat.lt_of_le_of_lt (Nat.pow_le_pow_left (Nat.le_of_lt Nat.lt_log2_self) _)
    rw [← Nat.pow_mul]
    apply Nat.pow_lt_pow_of_lt (by decide)
    exact Nat.mul_lt_mul_of_pos_left (by omega) (Nat.succ_pos _)
  exact Nat.lt_of_not_ge fun h => Nat.not_le_of_gt strict (Nat.pow_le_pow_left h 2)

#print axioms explicitHoles
#print axioms holesRate
#print axioms superPolynomial
end Grid
