import Grid
namespace Grid

def Signal (x : Col) (i a : Nat) : Prop := x i = a ∧ ∀ r, i < r → x r = 0

theorem signalBand {l h : Nat} {f : Col} (hp : 0 < h) (le : l ≤ h) :
    Signal (band l h f) h (f h) := by
  constructor
  · simp [band, Nat.ne_of_gt hp,le]
  intro r hr
  simp [band,show r ≠ 0 by omega,show ¬r ≤ h by omega]

def ramp (l h a extra : Nat) : Col := band l h
  (fun r => (r+1-l)*a + if r=h then extra else 0)

theorem rampStep {l h a extra : Nat} {x : Col} (hl : 2 ≤ l)
    (hx : ∀ r, l ≤ r → r ≤ h → x r = a + if r=h then extra else 0) :
    Step x (ramp l h a extra) := by
  apply bandStep
  intro r _ h1 h2
  rw [hx r h1 h2,show r+1-l=r-l+1 by omega,Nat.add_mul,Nat.one_mul]
  by_cases e : r=l
  · subst r
    simp [band,show l-1 ≠ 0 by omega, show ¬l ≤ l-1 by omega]
  simp only [band, show r-1 ≠ 0 by omega, if_false,
    show l ≤ r-1 ∧ r-1 ≤ h by omega,if_true, show r-1 ≠ h by omega,
    show r-1+1=r by omega, and_self]
  omega

theorem small {i a d : Nat} {x : Col} (hi : 2 ≤ i) (sx : Signal x i a) (hd : d < 1024) :
    ∃ z y, Run 0 x 4 z ∧ Step z y ∧ Signal y (i+1023) (1024*a+d) := by
  let j := i+1023
  let first := band i j (fun _ => a)
  have h1 : Step x first := vertical hi sx.1 (fun r h _ => sx.2 r h)
  have h2 : Step first (ramp i j a 0) := by
    apply rampStep hi
    intro r h e
    simp [first,band,show r≠0 by omega,h,e]
  have h3 : Step (ramp i j a 0) (point j (1024*a)) := by
    apply pointStep (by omega)
    simp [ramp,band,show j≠0 by omega,show i ≤ j by omega,show j+1-i=1024 by omega]
  have r3 := push (push (push (.nil : Run 0 x 0 x) h1) h2) h3
  cases d with
  | zero =>
    have h4 := pointStep (i:=j) (a:=1024*a) (by omega) (pointAt (by omega))
    exact ⟨_,_,push r3 h4,h4,signalBand (by omega) (by omega)⟩
  | succ d =>
    let supply := band 1 j (fun r => if r=j then 1+1024*a else 1)
    have h4 : Step (point j (1024*a)) supply := by
      apply bandStep
      intro r hr _ le
      by_cases e : r=j
      · subst r
        simp [point,band,show j≠0 by omega,show j-1≠0 by omega,
          show 1 ≤ j-1 by omega,show j-1 ≤ j by omega,
          show j-1≠j by omega,Nat.add_comm]
      by_cases e1 : r=1
      · subst r
        simp [point,band,show ¬j ≤ 1 by omega,show 1≠j by omega]
      simp [point,band,show r≠0 by omega,show ¬j ≤ r by omega,
        show r-1≠0 by omega,show 1 ≤ r-1 by omega,show r-1 ≤ j by omega,
        show r-1≠j by omega,e]
    have h5 : Step supply (ramp (j-d) j 1 (1024*a)) := by
      apply rampStep (by omega)
      intro r h le
      simp [supply,band,show r≠0 by omega,show 1 ≤ r by omega,le]
      split <;> omega
    refine ⟨_,_,push r3 h4,h5,?_⟩
    have t := signalBand (f:=fun r => (r+1-(j-d))*1 + if r=j then 1024*a else 0)
      (h:=j) (l:=j-d) (by omega) (by omega)
    simp only [if_true,Nat.mul_one,show j+1-(j-d)=d+1 by omega] at t
    rw [Nat.add_comm (1024*a)]
    simpa only [ramp,Nat.mul_one] using t

theorem digits (q d : Nat) (hd : d < 1024^q) :
    ∃ z, Run 0 seed (5*q) z ∧ Signal z (2+1023*q) d := by
  induction q generalizing d with
  | zero =>
    have : d=0 := by simpa using hd
    subst d
    exact ⟨seed,.nil,rfl,by intro r h; simp [seed,show r≠0 by omega]⟩
  | succ q ih =>
    rw [Nat.pow_succ] at hd
    obtain ⟨u,t,s⟩ := ih (d/1024) ((Nat.div_lt_iff_lt_mul (by decide)).2 hd)
    obtain ⟨_,v,h,st,e⟩ := small (by omega) s (Nat.mod_lt d (by decide : 0 < 1024))
    rw [Nat.div_add_mod] at e
    rw [Nat.mul_succ,Nat.mul_succ,← Nat.add_assoc]
    exact ⟨v,append t (push h st),e⟩
end Grid
