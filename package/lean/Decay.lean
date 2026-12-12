import Join

namespace Grid.Density

-- While j+1 ≤ 255m/256, each successive coefficient grows by at least 257/255.
theorem rise {m j : Nat} (h : 256*(j+1)≤255*m) :
    257*binom (2*m) j ≤ 255*binom (2*m) (j+1) := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos j)
  rw [Nat.mul_assoc,Nat.mul_assoc 255,binomStep (by omega : j<2*m),
    Nat.mul_left_comm 257,Nat.mul_left_comm 255]
  exact Nat.mul_le_mul_left _ (by omega)

theorem riseMany {m j : Nat} (k : Nat) (h : 256*(j+k)≤255*m) :
    257^k * binom (2*m) j ≤ 255^k * binom (2*m) (j+k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have prev := Nat.mul_le_mul_left 257 (ih (by omega))
    have next := Nat.mul_le_mul_left (255^k) (rise (by omega : 256*(j+k+1)≤255*m))
    rw [Nat.mul_left_comm 257 (255^k)] at prev
    rw [Nat.pow_succ,Nat.pow_succ 255,Nat.mul_comm (257^k),Nat.mul_assoc,Nat.mul_assoc]
    exact Nat.le_trans prev next

theorem doubleEvery96 {m j : Nat} (h : 256*(j+96)≤255*m) :
    2*binom (2*m) j ≤ binom (2*m) (j+96) := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by decide : 0<255) (n:=96))
  rw [← Nat.mul_assoc]
  exact Nat.le_trans (Nat.mul_le_mul_right _ (by decide : 255^96*2≤257^96)) (riseMany 96 h)

theorem repeatedDoubling {m j : Nat} (k : Nat) (h : 256*(j+96*k)≤255*m) :
    2^k * binom (2*m) j ≤ binom (2*m) (j+96*k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ,Nat.mul_comm (2^k),Nat.mul_assoc, Nat.mul_succ 96,← Nat.add_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_left 2 (ih (by omega))) (doubleEvery96 (by omega))

theorem expTail {m : Nat} (hm : 2^30≤m) :
    2^(m/24576) * binom (2*m) (m+m/128+1) ≤ maximum (m+1) := by
  let j := m-(m/128+1)
  have eq : binom (2*m) (m+m/128+1) = binom (2*m) j := by
    unfold binom j
    rw [flipP (2*m-(m+m/128+1)),show 2*m-(m-(m/128+1))=m+m/128+1 by omega,
      show 2*m-(m+m/128+1)=m-(m/128+1) by omega]
  rw [eq]
  have inc := repeatedDoubling (m/24576) (by unfold j; omega : 256*(j+96*(m/24576))≤255*m)
  have cap := peak (by omega : 0<2*m) (by unfold j; omega : j+96*(m/24576)≤2*m)
  rw [show 2*m/2=m by omega] at cap
  have e : maximum (m+1) = binom (2*m) m := by
    unfold maximum binom
    rw [Nat.add_sub_cancel,show 2*m-m=m by omega]
  rw [e]
  exact Nat.le_trans inc cap

-- Quantitative version in terms of distinct counts, the first gap and holes.
theorem exponentialDensity {m : Nat} (hm : 2^30≤m) :
    2^(m/24576) * holes (m+1) ≤ maximum (m+1) ∧
    ∀ g, IsGap (m+1) g → 2^(m/24576)*(maximum (m+1)+1-g) ≤ maximum (m+1) := by
  let last := maximum (m+1) - binom (2*m) (m+m/128+1)
  have lower : ∀ g, IsGap (m+1) g → last < g := by
    intro g hg
    exact Nat.lt_of_not_ge fun bad => hg.1 (denseInterval hm g bad)
  have bound : ∀ g, IsGap (m+1) g →
      2^(m/24576)*(maximum (m+1)+1-g) ≤ maximum (m+1) := by
    intro g hg
    have a := lower g hg
    unfold last at a
    exact Nat.le_trans (Nat.mul_le_mul_left _ (by omega)) (expTail hm)
  refine ⟨?_,bound⟩
  obtain ⟨g,hg⟩ := gapExists (Nat.succ_pos m)
  have le := (supportBounds (Nat.succ_pos m) hg).1
  change g ≤ supportSize (m+1) at le
  exact Nat.le_trans (Nat.mul_le_mul_left _ (by unfold holes; omega)) (bound g hg)

#print axioms expTail
#print axioms exponentialDensity
end Grid.Density
