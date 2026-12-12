import Blocks
namespace Grid

-- State after X columns. The last column can also carry its value down.
structure Stage (n X y C : Nat) : Prop where
  width : X ≤ n
  height : y < n
  start : 1027 ≤ y
  skew : y ≤ X+1027
  covers : ∀ a, a < C → ∀ w, Run 0 seed X (band y w (fun _ => a))

theorem initial {n : Nat} (hn : 1028 ≤ n) : Stage n 0 1027 1 := by
  refine ⟨by omega,by omega,by omega,by omega,?_⟩
  intro a ha w
  have eq : band 1027 w (fun _ => a)=seed := by
    funext r
    simp [point,band,seed,show a=0 by omega]
  rw [eq]
  exact .nil

def size (n X y : Nat) := min ((y-4)/1023) (min ((n-y)/5) ((n-X-3)/5))

theorem feasible {q n X y : Nat} (hq : 0 < q) :
    q ≤ size n X y ↔ 4+1023*q ≤ y ∧ y+5*q ≤ n ∧ X+5*q+3 ≤ n := by
  simp only [size,Nat.le_min]; omega

theorem noStep {n X y : Nat} :
    size n X y = 0 ↔ ¬∃ q, 0<q ∧ 4+1023*q ≤ y ∧ y+5*q ≤ n ∧ X+5*q+3 ≤ n := by
  constructor
  · rintro eq ⟨q,hq,h⟩
    have := (feasible hq).2 h
    omega
  intro none
  apply Classical.byContradiction; intro h
  exact none ⟨_,Nat.pos_of_ne_zero h,(feasible (Nat.pos_of_ne_zero h)).1 (Nat.le_refl _)⟩

variable {n X y C q : Nat}

theorem advance (s : Stage n X y C) (hq : 0 < q) (fit : q ≤ size n X y) :
    Stage n (X+(5*q+3)) (y+5*q-1) (C*radix q) := by
  obtain ⟨h1,h2,h3⟩ := (feasible hq).1 fit
  have := s.start
  have := s.skew
  refine ⟨by omega,by omega,by omega,by omega,?_⟩
  intro k hk w
  have pos : 0 < radix q := by
    apply Classical.byContradiction; intro h
    rw [show radix q=0 by omega, Nat.mul_zero] at hk
    omega
  have prev := s.covers _ ((Nat.div_lt_iff_lt_mul pos).2 hk) y
  have nxt := block (a:=k/radix q) hq h1 (Nat.mod_lt k pos) w
  rw [Nat.div_add_mod] at nxt
  exact append prev nxt

theorem finish (s : Stage n X y C) {a : Nat} (ha : a<C) : Attainable n a := by
  have hw := s.width
  have hy := s.height
  have hi := s.start
  by_cases done : X=n
  · have last := s.covers a ha (n-1)
    rw [done] at last
    have ok := realize (by omega) last
    simpa [band,show n-1≠0 by omega,show y≤n-1 by omega] using ok
  have p : Run 0 seed X (point y a) := s.covers a ha y
  have extra : ∀ w, Run 0 seed (X+w) (point y a) := by
    intro w
    induction w with
    | zero => exact p
    | succ w ih => exact push ih (pointStep (by omega) (pointAt (by omega)))
  have go : Step (point y a) (band y (n-1) (fun _ => a)) := by
    apply vertical (by omega : 2 ≤ y) (pointAt (by omega))
    intro r h _
    simp [point,band,show r≠0 by omega,show ¬r≤y by omega]
  have run := push (extra (n-X-1)) go
  rw [show X+(n-X-1)+1=n by omega] at run
  have done := realize (by omega) run
  simpa [band,show n-1≠0 by omega,show y≤n-1 by omega] using done

-- One step pays at most log2(n)+13 binary digits of overhead.
def cost (n : Nat) := n.log2+13

theorem price (hq : 0<q) (fit : 5*q ≤ n) :
    2^(2*(5*q+3)) ≤ radix q * 2^cost n := by
  have h : 40*q ≤ 2^(n.log2+7) := by
    rw [show n.log2+7=n.log2+1+6 by omega,Nat.pow_add]
    have hn := Nat.lt_log2_self (n:=n)
    change 40*q ≤ 2^(n.log2+1)*64
    omega
  rw [show 2*(5*q+3)=10*q+6 by omega,Nat.pow_add,
    show cost n=n.log2+7+6 by unfold cost; omega,Nat.pow_add 2 (n.log2+7),
    ← Nat.mul_assoc]
  apply Nat.mul_le_mul_right
  exact Nat.le_trans (radixBound hq) (by rw [Nat.mul_comm (40*q)]; exact Nat.mul_le_mul_left _ h)

def Paid (n X C l : Nat) := 2^(2*X) ≤ C * 2^(l*cost n)

theorem pay {l : Nat} (p : Paid n X C l) (hq : 0 < q) (fit : 5*q ≤ n) :
    Paid n (X+(5*q+3)) (C*radix q) (l+1) := by
  unfold Paid
  rw [Nat.mul_add, Nat.pow_add, Nat.add_mul, Nat.one_mul,Nat.pow_add]
  apply Nat.le_trans (Nat.mul_le_mul p (price hq fit))
  exact Nat.le_of_eq (by ac_rfl)

end Grid
