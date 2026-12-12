import Gap
import Words
namespace Grid

-- A single statement giving existence, the first-gap bounds and the
-- support bounds. It has no input other than n and its lower threshold.
theorem mainResult (n : Nat) (hn : 1028 ≤ n) :
    ∃ g, IsGap n g ∧ 4^n ≤ g * 2^(2064 + 512*(n.log2+1)*(n.log2+13)) ∧
      g ≤ supportSize n ∧ supportSize n ≤ 4^n := by
  obtain ⟨g,hg⟩ := gapExists (by omega : 0<n)
  exact ⟨g,hg,(gapBounds hn hg).1,supportBounds (by omega) hg⟩

theorem uniqueGap {n a b : Nat} (ha : IsGap n a) (hb : IsGap n b) : a=b := by
  have h : ¬ a < b := fun e => ha.1 (hb.2 _ e)
  have k : ¬ b < a := fun e => hb.1 (ha.2 _ e)
  omega

-- The actual 2056 boundary. For each i<257 the next choice is 1.
-- Thus the state after i steps is X=8i, y=1027+4i. At i=257 no
-- positive size remains. The signed upper bound really is -1.
theorem regression2056 :
    (∀ i : Nat, i<257 → size 2056 (8*i) (1027+4*i) = 1) ∧
    size 2056 (8*257) (1027+4*257) = 0 ∧
    ((2056 : Int) - 8*257 - 3)/5 = -1 := by
  refine ⟨?_,by decide,by decide⟩
  intro i hi
  unfold size
  omega

theorem wordInterval (n k : Nat) (hn : 1028 ≤ n)
    (hk : k*2^overhead n < 4^n) :
    ∃ mask, (routes mask (n-1) (n-1)).Nodup ∧
      (routes mask (n-1) (n-1)).length = k :=
  (wordEquivalence (by omega : 0<n)).mp (fullInterval n k hn hk)

#print axioms wordInterval
#print axioms mainResult
#print axioms uniqueGap
#print axioms regression2056
#print axioms noStep
#print axioms block
#print axioms realize
end Grid
