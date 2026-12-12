import Loss
import Words

namespace Grid

abbrev Cell := Nat × Nat
abbrev Mask := Nat → Nat → Bool

def corners (m : Nat) : Nat → List Cell
  | 0 => []
  | d+1 => corners m d ++
    (List.range (d+1)).map (fun a => (m-(d-a),a)) ++
    (List.range (d+1)).map (fun a => (a,m-(d-a)))

theorem cornerLength (m d : Nat) : (corners m d).length = d*(d+1) := by
  induction d with
  | zero => simp [corners]
  | succ d ih =>
    simp only [corners,List.length_append,List.length_map,List.length_range,ih,
      Nat.succ_eq_add_one,Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul]

theorem inCorner {m j i d : Nat} (hj : j≤m) (hi : i≤m)
    (h : i+(m-j)<d ∨ j+(m-i)<d) : (j,i) ∈ corners m d := by
  induction d with
  | zero => omega
  | succ d ih =>
    rw [corners,List.mem_append,List.mem_append]
    by_cases prev : i+(m-j)<d ∨ j+(m-i)<d
    · exact Or.inl (Or.inl (ih prev))
    rcases h with h|h
    · exact Or.inl (Or.inr (List.mem_map.mpr ⟨i,List.mem_range.mpr (by omega),
        Prod.ext (by dsimp; omega) rfl⟩))
    · exact Or.inr (List.mem_map.mpr ⟨j,List.mem_range.mpr (by omega),
        Prod.ext rfl (by dsimp; omega)⟩)

def shut (c : Cell) (u : Mask) : Mask :=
  fun j i => if (j,i)=c then false else u j i

def choices : List Cell → List Mask
  | [] => [fun _ _ => true]
  | c::xs => choices xs ++ (choices xs).map (shut c)

theorem choicesLength (xs : List Cell) : (choices xs).length = 2^xs.length := by
  induction xs with
  | nil => simp [choices]
  | cons c xs ih => simp [choices,ih,Nat.pow_succ,Nat.mul_two]

def restricted (u : Mask) (xs : List Cell) : Mask :=
  fun j i => if (j,i) ∈ xs then u j i else true

theorem listed (u : Mask) (xs : List Cell) : restricted u xs ∈ choices xs := by
  induction xs with
  | nil => simp only [choices,List.mem_singleton]; funext j i; simp [restricted]
  | cons c xs ih =>
    rw [choices,List.mem_append]
    cases h : u c.1 c.2 with
    | false =>
      right
      refine List.mem_map.mpr ⟨_,ih,?_⟩
      funext j i
      by_cases e : (j,i)=c
      · subst c; simp [shut,restricted,h]
      simp only [shut,restricted,List.mem_cons,e,false_or,if_false]
    | true =>
      left
      have eq : restricted u (c::xs) = restricted u xs := by
        funext j i
        by_cases e : (j,i)=c
        · subst c; simp [restricted,h]
        simp only [restricted,List.mem_cons,e,false_or]
      rwa [eq]

-- This list can overcount. A repeated value only weakens the upper bound.
def candidates (m d : Nat) : List Nat :=
  (choices (corners m d)).map (fun v => (routes v m m).length)

theorem upperTail (m d : Nat) :
    (candidates m d).length = 2^(d*(d+1)) ∧
    ∀ k, Attainable (m+1) k → P m m < k + binom m d → k ∈ candidates m d := by
  constructor
  · simp [candidates,choicesLength,cornerLength]
  intro k att high
  obtain ⟨u,p,t,eq⟩ := att
  change p m m = k at eq
  have t' : Tally (m+1) (restricted u (corners m d)) p := by
    intro j hj i hi
    have e : restricted u (corners m d) j i = u j i := by
      unfold restricted
      split
      · rfl
      next absent =>
        cases closed : u j i with
        | true => rfl
        | false =>
          have far : ¬(i+(m-j)<d ∨ j+(m-i)<d) :=
            fun near => absent (inCorner (by omega) (by omega) near)
          have bound := awayFromCorners (d:=d) t (by omega) (by omega) closed
            (by omega) (by omega)
          unfold loss at bound
          have cap := tallyLe t m m (by omega) (by omega)
          omega
    rw [e]
    exact t j hj i hi
  exact List.mem_map.mpr ⟨_,listed u _,(routeCount t' m m (by omega) (by omega)).symm.trans eq⟩

theorem tallyCap (n j : Nat) : tallySize n j ≤ j := by
  induction j with
  | zero => simp [tallySize]
  | succ j ih => rw [tallySize]; split <;> omega

-- Charge each supported integer in [cutoff,j) to one list entry.
theorem listBound (n cutoff j : Nat) (xs : List Nat)
    (h : ∀ a, cutoff ≤ a → a<j → Attainable n a → a∈xs) :
    tallySize n j ≤ cutoff + xs.length := by
  induction j generalizing xs with
  | zero => simp [tallySize]
  | succ j ih =>
    by_cases low : j<cutoff
    · have := tallyCap n (j+1); omega
    rw [tallySize]
    split
    next att =>
      have mem := h j (by omega) (by omega) att
      have len := List.length_pos_of_mem mem
      have z := ih (xs.erase j) fun a lo hi ha =>
        (List.mem_erase_of_ne (by omega : a≠j)).mpr (h a lo (by omega) ha)
      rw [List.length_erase_of_mem mem] at z
      omega
    next =>
      exact ih xs fun a lo hi ha => h a lo (by omega) ha

noncomputable def holes (n : Nat) := maximum n + 1 - supportSize n

theorem missingBound {m d : Nat} (hd : d≤m) :
    binom m d - 2^(d*(d+1)) ≤ holes (m+1) := by
  have cap : binom m d ≤ P m m := by
    unfold binom
    apply Nat.le_trans (pMono (Nat.sub_le m d) d)
    rw [flipP m d]
    exact pMono hd m
  obtain ⟨len,cover⟩ := upperTail m d
  have z := listBound (m+1) (P m m+1-binom m d) (P m m+1) (candidates m d)
    fun k lo _ att => cover k att (by omega)
  rw [len] at z
  unfold holes supportSize maximum
  simp only [Nat.add_sub_cancel]
  omega

#print axioms upperTail
#print axioms missingBound
end Grid
