import Grid
namespace Grid

inductive Move where
  | right
  | down

abbrev Word := List Move

-- Words are stored last move first. At an open origin the empty word
-- is the unique route. A closed destination has no routes.
def routes (m : Nat → Nat → Bool) : Nat → Nat → List Word
  | 0, 0 => if m 0 0 then [[]] else []
  | j+1, 0 => if m (j+1) 0 then (routes m j 0).map (Move.right :: ·) else []
  | 0, i+1 => if m 0 (i+1) then (routes m 0 i).map (Move.down :: ·) else []
  | j+1, i+1 =>
    if m (j+1) (i+1) then
      (routes m j (i+1)).map (Move.right :: ·) ++
      (routes m (j+1) i).map (Move.down :: ·)
    else []

theorem prependUnique (d : Move) {ws : List Word} (h : ws.Nodup) :
    (ws.map (d :: ·)).Nodup := by
  exact List.Pairwise.map _ (fun a b (ne : a≠b) eq => ne (List.cons.inj eq).2) h

theorem uniqueRoutes (m : Nat → Nat → Bool) (j i : Nat) :
    (routes m j i).Nodup := by
  induction j generalizing i with
  | zero =>
    induction i with
    | zero => rw [routes]; split <;> simp
    | succ i ih => rw [routes]; split; exact prependUnique _ ih; simp
  | succ j ih =>
    induction i with
    | zero => rw [routes]; split; exact prependUnique _ (ih 0); simp
    | succ i prev =>
      rw [routes]
      split
      · apply List.pairwise_append.mpr
        refine ⟨prependUnique _ (ih _), prependUnique _ prev, ?_⟩
        intro a ha b hb
        obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
        obtain ⟨_,_,rfl⟩ := List.mem_map.mp hb
        simp
      simp

theorem routeTally (n : Nat) (m : Nat → Nat → Bool) :
    Tally n m (fun j i => (routes m j i).length) := by
  intro j _ i _
  cases j <;> cases i <;> simp only [routes] <;> split <;> simp_all

theorem routeCount {n : Nat} {m p} (h : Tally n m p) (j i : Nat)
    (hj : j<n) (hi : i<n) : p j i = (routes m j i).length := by
  induction j generalizing i with
  | zero =>
    induction i with
    | zero => rw [h 0 hj 0 hi, routes]; split <;> simp
    | succ i prev =>
      rw [h 0 hj (i+1) hi, routes]
      split <;> simp [prev (by omega)]
  | succ j ih =>
    induction i with
    | zero =>
      rw [h _ hj 0 hi, routes]
      split <;> simp [ih 0 (by omega) hi]
    | succ i prev =>
      rw [h _ hj _ hi, routes]
      split <;> simp [ih (i+1) (by omega) hi, prev (by omega)]

theorem wordEquivalence {n k : Nat} (hn : 0<n) :
    Attainable n k ↔ ∃ m, (routes m (n-1) (n-1)).Nodup ∧
      (routes m (n-1) (n-1)).length = k := by
  constructor
  · rintro ⟨m,p,t,rfl⟩
    exact ⟨m,uniqueRoutes _ _ _,(routeCount t _ _ (by omega) (by omega)).symm⟩
  rintro ⟨m,_,h⟩
  exact ⟨m,_,routeTally n m,h⟩

#print axioms wordEquivalence
end Grid
