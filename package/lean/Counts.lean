import Scarcity

namespace Grid

theorem openMaximum {n : Nat} (hn : 0<n) :
    Attainable n (maximum n) ∧ ∀ k, Attainable n k → k ≤ maximum n := by
  constructor
  · refine ⟨fun _ _ => true,P,?_,rfl⟩
    intro j _ i _
    cases j <;> cases i <;> simp [P]
    rw [flipP,P.eq_1]
  intro k h
  obtain ⟨u,p,t,rfl⟩ := h
  exact tallyLe t _ _ (by omega) (by omega)

open Classical in
noncomputable def missing (n : Nat) : Nat → List Nat
  | 0 => []
  | j+1 => if Attainable n j then missing n j else j :: missing n j

theorem missingSpec (n j : Nat) :
    (missing n j).Nodup ∧
    (∀ k, k ∈ missing n j ↔ k<j ∧ ¬Attainable n k) ∧
    (missing n j).length + tallySize n j = j := by
  induction j with
  | zero => simp [missing,tallySize]
  | succ j ih =>
    obtain ⟨distinct,mem,len⟩ := ih
    rw [missing,tallySize]
    split
    next yes =>
      refine ⟨distinct,?_,by omega⟩
      intro k
      rw [mem]
      by_cases hit : k=j
      · subst k; simp [yes]
      have eq : k<j ↔ k<j+1 := by omega
      rw [eq]
    next no =>
      refine ⟨List.nodup_cons.mpr ⟨fun h => Nat.lt_irrefl _ ((mem j).mp h).1,distinct⟩,
        ?_,by rw [List.length_cons]; omega⟩
      intro k
      rw [List.mem_cons,mem]
      by_cases hit : k=j
      · subst k; simp [no]
      simp only [hit,false_or,show k<j ↔ k<j+1 by omega]

-- Characterization without using the tally or the support in the predicate.
theorem holesMeaning {n : Nat} (hn : 0<n) :
    ∃ xs : List Nat, xs.Nodup ∧ xs.length = holes n ∧
      ∀ k, k ∈ xs ↔ k ≤ maximum n ∧ ∀ u, (routes u (n-1) (n-1)).length ≠ k := by
  obtain ⟨distinct,mem,len⟩ := missingSpec n (maximum n+1)
  refine ⟨_,distinct,by unfold holes supportSize; omega,?_⟩
  intro k
  rw [mem,Nat.lt_succ_iff,wordEquivalence hn]
  constructor
  · exact fun ⟨le,bad⟩ => ⟨le,fun u eq => bad ⟨u,uniqueRoutes _ _ _,eq⟩⟩
  · rintro ⟨le,all⟩
    exact ⟨le,fun ⟨u,_,eq⟩ => all u eq⟩

-- Four applications of Pascal's weight identity avoid enumerating boards.
theorem example100 : 2715800 ≤ holes 100 := by
  have a := weight 0 95
  have b := weight 1 95
  have c := weight 2 95
  have d := weight 3 95
  rw [P.eq_1] at a
  change P 1 95 * 1 = 1 * 96 at a
  change P 2 95 * 2 = P 1 95 * 97 at b
  change P 3 95 * 3 = P 2 95 * 98 at c
  change P 4 95 * 4 = P 3 95 * 99 at d
  have e : binom 99 4 = 3764376 := by
    change P 95 4 = _
    rw [flipP]
    omega
  have z := missingBound (by decide : 4≤99)
  rw [e] at z
  exact z

#print axioms openMaximum
#print axioms holesMeaning
#print axioms example100
end Grid
