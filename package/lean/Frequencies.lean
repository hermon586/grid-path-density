import Corners

namespace Grid

-- A complete list without repeats is a certificate of exact cardinality.
def HasFrequency (n k r : Nat) : Prop :=
  ∃ xs : List (Board n), xs.Nodup ∧ xs.length = r ∧ ∀ b, b ∈ xs ↔ boardCount b = k

private theorem lengthBound {α : Type} {xs ys : List α} (nd : xs.Nodup)
    (sub : ∀ x, x ∈ xs → x ∈ ys) : xs.length ≤ ys.length := by
  classical
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨absent,tail⟩ := List.nodup_cons.mp nd
    have mem := sub x (by simp)
    have bound := ih (ys:=ys.erase x) tail fun y hy =>
      (List.mem_erase_of_ne (by rintro rfl; contradiction : y ≠ x)).mpr
        (sub y (List.mem_cons_of_mem _ hy))
    rw [List.length_erase_of_mem mem] at bound
    have := List.length_pos_of_mem mem
    rw [List.length_cons]
    omega

theorem frequencyUnique {n k r s : Nat} (a : HasFrequency n k r)
    (b : HasFrequency n k s) : r=s := by
  obtain ⟨xs,nd,rfl,mem⟩ := a
  obtain ⟨ys,nd',rfl,mem'⟩ := b
  exact Nat.le_antisymm (lengthBound nd fun x h => (mem' x).mpr ((mem x).mp h))
    (lengthBound nd' fun x h => (mem x).mpr ((mem' x).mp h))

def topBoards (m : Nat) : Nat → List (Board (m+1))
  | 0 => [pairBoard m true true]
  | 1 => [pairBoard m false true, pairBoard m true false]
  | 2 => [pairBoard m false false]
  | _+3 => []

def topMultiplicity : Nat → Nat
  | 0 => 1
  | 1 => 2
  | 2 => 1
  | _+3 => 0

theorem topList {m : Nat} (hm : 0<m) (j : Nat) :
    (topBoards m j).Nodup ∧ (topBoards m j).length = topMultiplicity j := by
  match j with
  | 0 | 1 | 2 | _+3 => simp [topBoards,topMultiplicity,pairUnique hm]

theorem pairListed {m : Nat} (hm : 0<m) (x y : Bool) (j : Nat) :
    pairBoard m x y ∈ topBoards m j ↔ dropBit x + dropBit y = j := by
  match j with
  | 0 | 1 | 2 | _+3 =>
    cases x <;> cases y <;> simp [topBoards,pairUnique hm,dropBit] <;> omega

theorem topSpec {m j : Nat} (hm : 0<m) (hj : j<m+1) (b : Board (m+1)) :
    b ∈ topBoards m j ↔ boardCount b = P m m - j := by
  have cap : m+1 ≤ P m m := by
    rw [← oneStepP m]
    exact pMono hm m
  have forPair : ∀ x y, pairBoard m x y ∈ topBoards m j ↔
      boardCount (pairBoard m x y) = P m m - j := by
    intro x y
    rw [pairListed hm]
    have := pairCount hm x y
    omega
  constructor
  · intro mem
    have pair : ∃ x y, b = pairBoard m x y := by
      match j with
      | 0 => exact ⟨true,true,List.mem_singleton.mp mem⟩
      | 1 =>
        rcases List.mem_cons.mp mem with e | e
        · exact ⟨false,true,e⟩
        exact ⟨true,false,List.mem_singleton.mp e⟩
      | 2 => exact ⟨false,false,List.mem_singleton.mp mem⟩
      | _+3 => simp [topBoards] at mem
    obtain ⟨x,y,rfl⟩ := pair
    exact (forPair x y).mp mem
  · intro eq
    obtain ⟨x,y,rfl⟩ := onlyPairs b (by omega)
    exact (forPair x y).mpr eq

theorem topFrequency {n j : Nat} (hn : 2≤n) (hj : j<n) :
    HasFrequency n (maximum n - j) (topMultiplicity j) := by
  cases n with
  | zero => omega
  | succ m =>
    obtain ⟨nd,len⟩ := topList (by omega : 0<m) j
    exact ⟨_,nd,len,topSpec (by omega) hj⟩

theorem exactTop (n : Nat) (hn : 3≤n) :
    HasFrequency n (maximum n) 1 ∧ HasFrequency n (maximum n - 1) 2 ∧
    HasFrequency n (maximum n - 2) 1 ∧
    ∀ j, 3≤j → j<n → HasFrequency n (maximum n - j) 0 := by
  have h : 2≤n := by omega
  refine ⟨topFrequency h (j:=0) (by omega),topFrequency h (j:=1) (by omega),
    topFrequency h (j:=2) (by omega),?_⟩
  intro j lo hi
  obtain ⟨r,rfl⟩ : ∃ r, j=r+3 := ⟨j-3,by omega⟩
  exact topFrequency h hi

theorem zeroFrequency {n k : Nat} (hn : 0<n) :
    HasFrequency n k 0 ↔ ¬Attainable n k := by
  rw [boardEquivalence hn]
  constructor
  · rintro ⟨xs,_,len,mem⟩ ⟨b,eq⟩
    have h := List.length_pos_of_mem ((mem b).mpr eq)
    omega
  · intro absent
    exact ⟨[],by simp,rfl,fun b => by simp [show boardCount b ≠ k from
      fun eq => absent ⟨b,eq⟩]⟩

#print axioms frequencyUnique
#print axioms topFrequency
#print axioms exactTop
#print axioms zeroFrequency
end Grid
