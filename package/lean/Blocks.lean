import Digits
import Pascal
namespace Grid

def rect (y e a j : Nat) : Col := band y e (fun r => P j (r-y)*a)

theorem rectangle {c y e a : Nat} (hy : 2 ≤ y) (hc : c < y) (j : Nat) :
    Run c (point y a) (j+1) (rect y e a j) := by
  induction j with
  | zero =>
    have s : Step (point y a) (band y e (fun _ => a)) := by
      apply vertical hy (pointAt (by omega))
      intro r h _
      simp [point,band,show r≠0 by omega, show ¬r≤y by omega]
    have eq : rect y e a 0 = band y e (fun _ => a) := by simp [rect,P]
    rw [eq]
    exact .snoc .nil s (bandBlank hc)
  | succ j ih =>
    apply Run.snoc ih _ (bandBlank hc)
    apply bandStep
    intro r hr h le
    by_cases he : r=y
    · subst r
      simp [rect,band,show y ≠ 0 by omega,show y-1 ≠ 0 by omega,
        show ¬y ≤ y-1 by omega,le,flipP j 0,P]
    simp only [rect,band,show r≠0 by omega, show r-1≠0 by omega,
      show y≤r ∧ r≤e by omega,show y≤r-1 ∧ r-1≤e by omega,if_false,if_true,and_self]
    have ep : P (j+1) (r-y) = P j (r-y) + P (j+1) (r-1-y) := by
      conv => lhs; rw [show r-y=r-1-y+1 by omega,P]
      rw [show r-1-y+1=r-y by omega]
    rw [ep,Nat.add_mul]

-- Stop the upper construction immediately before its final column.
theorem lastDigit {q d : Nat} (hq : 0<q) (hd : d < 1024^q) :
    ∃ p u, Run 0 seed (5*q+1) p ∧ Step p u ∧ Signal u (2+1023*q) d := by
  cases q with
  | zero => omega
  | succ q =>
    rw [Nat.pow_succ] at hd
    obtain ⟨u,t,s⟩ := digits q (d/1024) ((Nat.div_lt_iff_lt_mul (by decide)).2 hd)
    obtain ⟨p,v,h,st,e⟩ := small (by omega) s (Nat.mod_lt d (by decide : 0 < 1024))
    have clear : Run 0 seed 2 seed := push (push .nil (clearStep seed)) (clearStep seed)
    rw [Nat.div_add_mod] at e
    rw [show 5*(q+1)+1=2+(5*q+4) by omega,show 2+1023*(q+1)=2+1023*q+1023 by omega]
    exact ⟨p,v,append clear (append t h),st,e⟩

-- The last digit column continues vertically to the bottom bridge.
-- Truncating the preceding column below b prevents unwanted inputs.
theorem merge {p u : Col} {b e D A : Nat} (he : b < e) (st : Step p u)
    (val : u b = D) :
    ∃ z, Step (mix b p (point e A)) z ∧ Signal z e (A+D) := by
  let z : Col := fun r => if r≤b then u r else if r<e then D else if r=e then A+D else 0
  refine ⟨z,⟨by simp [z,st.1],?_⟩,by simp [z,show ¬e≤b by omega],?_⟩
  · intro r hr
    by_cases small : r≤b
    · simpa [mix,z,small,show r-1≤b by omega] using st.2 r hr
    by_cases large : e<r
    · left; simp [z,small,show ¬r<e by omega,show r≠e by omega]
    right
    have prev : z (r-1)=D := by
      by_cases eq : r-1=b
      · simp [z,eq,val]
      simp [z,show ¬r-1≤b by omega,show r-1<e by omega]
    rw [prev]
    by_cases eq : r=e
    · subst r; simp [z,small,mix,pointAt (show 0<e by omega)]
    simp [z,small,mix,point,band,show r≠0 by omega,show r<e by omega,show ¬e≤r by omega]
  · intro r h
    simp [z,show ¬r≤b by omega,show ¬r<e by omega,show r≠e by omega]

-- w is the final row of the clean output column. Usually w=e.
-- On the right boundary it may run all the way down to the exit.
theorem block {q y a d : Nat} (hq : 0 < q) (hy : 4+1023*q ≤ y) (hd : d < radix q)
    (w : Nat) : Run 0 (point y a) (5*q+3) (band (y+5*q-1) w (fun _ => radix q*a+d)) := by
  let b := 2+1023*q
  let e := y+5*q-1
  have hc : b+1 < y := by omega
  have ye : y ≤ e := by omega
  obtain ⟨p,u,top,st,signal⟩ := lastDigit hq (Nat.lt_of_lt_of_le hd (digitFits q))
  have lower := rectangle (c:=b+1) (y:=y) (e:=e) (a:=a) (by omega) hc (5*q-1)
  rw [show 5*q-1+1=5*q by omega] at lower
  have val : rect y e a (5*q-1) e = radix q*a := by
    simp [rect,band,radix,ye,show e≠0 by omega,show e-y=5*q-1 by omega]
  have lower' := Run.snoc lower (pointStep (by omega) val)
    (bandBlank (by omega : b+1 < e))
  have both := stack top lower'
  have init : mix b seed (point y a) = point y a := by
    funext r
    by_cases h : r≤b
    · simp [mix,h,point,band,seed,show ¬y≤r by omega]
    simp [mix,h]
  rw [init] at both
  obtain ⟨z,join,out⟩ := merge (A:=radix q*a) (by omega : b<e) st signal.1
  exact push (push both join) (vertical (by omega) out.1 (fun r h _ => out.2 r h))
end Grid
