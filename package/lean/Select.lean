import Cut
namespace Grid.Density

def gated (f : Nat → Nat) (g : Nat → Bool) (x : Nat) := if g x then f x else 0

theorem select {F k : Nat} {xs : List Nat} {f : Nat → Nat}
    (h : Rep F (xs.map f) k) (nd : xs.Nodup) :
    ∃ r g, r<F ∧ k=r+(xs.map (gated f g)).sum := by
  induction xs generalizing k with
  | nil => exact ⟨k,fun _ => false,h,rfl⟩
  | cons x xs ih =>
    obtain ⟨absent,tail⟩ := List.nodup_cons.mp nd
    rw [List.map_cons,Rep] at h
    have choice : ∃ b : Bool, ∃ j, Rep F (xs.map f) j ∧ k=j+(if b then f x else 0) := by
      rcases h with skip|⟨j,hj,eq⟩
      · exact ⟨false,k,skip,rfl⟩
      · exact ⟨true,j,hj,eq⟩
    obtain ⟨b,j,hj,eq⟩ := choice
    obtain ⟨r,g,hr,e⟩ := ih hj tail
    let new := fun i => if i=x then b else g i
    have same : xs.map (gated f new)=xs.map (gated f g) := by
      apply List.map_congr_left
      intro i mem
      have ne : i≠x := by rintro rfl; contradiction
      simp [gated,new,ne]
    refine ⟨r,new,hr,?_⟩
    rw [List.map_cons,List.sum_cons,same,show gated f new x=(if b then f x else 0) by
      simp [gated,new]]
    omega

theorem rampIndices (s d : Nat) : (ramp id s d).Nodup ∧
    ∀ j∈ramp id s d, s≤j ∧ j≤s+d := by
  induction d with
  | zero => simp [ramp]
  | succ d ih =>
    rw [ramp]
    constructor
    · exact List.nodup_cons.mpr ⟨fun h => by have := ih.2 _ h; simp at this; omega,ih.1⟩
    intro j h
    rcases List.mem_cons.mp h with rfl|mem
    · simp; omega
    · have := ih.2 _ mem; omega

def indices (m : Nat) := ((List.range (m+1)).filter fun j =>
  decide (j<3*m/7 ∨ m/2<j)) ++ ramp id (3*m/7) (m/2-3*m/7)

theorem idxDistinct (m : Nat) : (indices m).Nodup := by
  have r := rampIndices (3*m/7) (m/2-3*m/7)
  unfold indices List.Nodup
  rw [List.pairwise_append]
  refine ⟨List.Pairwise.filter _ List.nodup_range,r.1,?_⟩
  intro i hi j hj
  have a := of_decide_eq_true (List.mem_filter.mp hi).2
  have b := r.2 _ hj
  omega

theorem reordered (m : Nat) (f : Nat → Nat) :
    (indices m).map f = weights m f
      (((List.range (m+1)).filter fun j => decide (j<3*m/7 ∨ m/2<j)).map f) := by
  have mapRamp : ∀ d, (ramp id (3*m/7) d).map f=ramp f (3*m/7) d := by
    intro d
    induction d with
    | zero => simp [ramp]
    | succ d ih => simp [ramp,ih]
  unfold indices weights
  rw [List.map_append,mapRamp]

theorem chooseGates {m k F : Nat} (h : Rep F (allWeights m) k) :
    ∃ r g, r<F ∧ k=r+total (gated (mid m) g) (m+1) := by
  have a : Rep F ((indices m).map (mid m)) k := by rw [reordered]; exact h
  obtain ⟨r,g,hr,eq⟩ := select a (idxDistinct m)
  refine ⟨r,g,hr,?_⟩
  rw [reordered] at eq
  unfold weights at eq
  rw [sumJoin] at eq
  rw [partitionSum (s:=3*m/7) (z:=m/2) _ (by omega) (by omega)]
  exact eq

#print axioms chooseGates
end Grid.Density
