import CrestPassDawn
namespace Screen.DuoPass.FifthHigh
open Interval Layers Current.Wide.Arch
noncomputable section
variable {a c r m i b j x y k u v : Nat} {P : Board}
set_option maxHeartbeats 1500000
open Current.Wide.Arch.CrestPass
open Screen.Coast
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
open Screen.Coast.Narrow
set_option maxRecDepth 5000
namespace Dawn

variable {s t n : Nat} {p q r' : Joint}

theorem mark (h : (s,b) ∈ rim) (l : p ∈ glyphs) (u : q ∈ glyphs)
    (v : r' ∈ restricted false) (d : p.h=true) (z : q.q=true) :
    (openAt p q r' s,(b+space p.q+gap q+gap r')%2) ∈ sink false := by
  have g : (rim.all fun a=>glyphs.all fun p=>glyphs.all fun q=>(restricted false).all fun r=>
    if p.h=true ∧ q.q=true then
      decide ((openAt p q r a.1,(a.2+space p.q+gap q+gap r)%2) ∈ sink false)
    else true) = true := by decide +kernel
  have t:=List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp g _ h) _ l) _ u) _ v
  rw [ite_eq_left ⟨d,z⟩] at t
  exact of_decide_eq_true t

theorem darkRead (n : Nat) (l : 3≤i) (u : i≤3+2*n) (e : i%2=1)
    (f : ∀ j, 1≤j → j≤3+2*n → joint a k P j ∈ glyphs)
    (p : (joint a k P i).q=true)
    (d : ∀ j, 1≤j → j<i → joint a k P j ∈ restricted false)
    (h : (s,rem a k P (3+2*n)%2) ∈ orbit true) :
    CrestRead.inside (joint a k P) right n s = 1 := by
  induction n generalizing s with
  | zero =>
    have eq : rem a k P 3 = 1+gap (joint a k P 1)+gap (joint a k P 2)+gap (joint a k P 3) := by
      rw [rem,Trio.base];omega
    change (s,rem a k P 3%2) ∈ orbit true at h
    rw [eq] at h;rw [CrestRead.inside]
    rw [show i=3 by omega] at p
    exact darkEnd h (f _ (by omega) (by omega)) (d _ (by omega) (by omega))
      (d _ (by omega) (by omega)) p
  | succ n ih =>
    rw [CrestRead.inside]
    rw [show 3+2*(n+1)=3+2*n+1+1 by omega,add _ _ _ (by omega)] at h
    by_cases b : i=3+2*n+2
    · rw [b] at p
      exact read n (fun j l u=>d j l (by omega)) (darkStep h
        (f _ (by omega) (by omega)) (d _ (by omega) (by omega)) p)
    exact ih (by omega) (fun j l u=>f j l (by omega)) (nextOrbit h
      (f _ (by omega) (by omega)) (f _ (by omega) (by omega)))

theorem qOff (h : p ∈ glyphs) (d : p.q=false) : p ∈ restricted false := by
  simp [glyphs] at h
  rcases h with rfl|rfl|rfl|rfl <;> first|decide|contradiction

theorem qOn (h : p ∈ glyphs) (d : p.h=true) : p ∈ restricted true := by
  simp [glyphs] at h
  rcases h with rfl|rfl|rfl|rfl <;> first|decide|contradiction

def First (a m i : Nat) (P : Board) :=
  3≤i ∧ i≤m ∧ i%2=1 ∧ P (3*a+i) ∧ ∀ j, 1≤j → j<i → ¬P (3*a+j)

theorem dawn (sz : Bounds a c k m) (f : Room a c (3*a) P) (q0 : P (3*a))
    (cap : ∀ t, P t → t<4*a) (low : hs a P%2=0)
    (few : pop (CrestPass.hole a P) (m+1) (k+1)≤2)
    (first : First a m i P) : Loss a c off P := by
  have :=sz.sum; have :=sz.offset; have :=sz.l; have :=sz.w
  by_cases g : P (3*a+k+m)
  case neg =>
    exact Narrow.bare sz f q0 (fun _ p=>Nat.le_of_lt (cap _ p))
      (.inr (iff_of_false (fun p=>Nat.lt_irrefl _ (cap _ p)) g)) low few
  refine readBoard sz.toSize sz.e (by omega) f q0 (fun _ p=>Nat.le_of_lt (cap _ p)) few ?_
  intro n s eq h w
  have l : (joint a k P m).h=true:=onB.mpr g
  have high : (joint a k P i).q=true:=onB.mpr first.2.2.2.1
  have d (j) (u : 1≤j) (v : j<i) : joint a k P j ∈ restricted false :=
    qOff (w j u (by have :=first.2.1;omega)) (offB.mpr (first.2.2.2.2 _ u v))
  have z : hs a P = 1 + space (joint a k P 1).q + pop (CrestPass.hole a P) 2 (k+m) := by
    have t : CrestPass.hole a P a := by rw [CrestPass.hole,show 3*a+a=4*a by omega];exact fun p=>Nat.lt_irrefl _ (cap _ p)
    unfold hs
    rw [grow _ (by omega),bit1 t,show a=k+m+1 by omega,
      grow _ (by omega),Rim.popAdd _ (j:=2) (by omega) (by omega),
      grow _ (by omega),pop0 (by intro t l u;omega)]
    rw [show a=k+m+1 by omega] at g
    rw [bit0 (x:=k+m) (P:=CrestPass.hole _ _) (by unfold CrestPass.hole;rw [←Nat.add_assoc];exact fun q=>q g)]
    simp only [joint,spaceInk];omega
  rw [z,←eq,splitCount _ _ _ _ (by omega)] at low
  rw [←eq] at h l
  rw [offB.mpr (show ¬P (4*a) from fun p=>Nat.lt_irrefl _ (cap _ p)),header]
  have parity : rem a k P (3+2*n)%2 = (pop (CrestPass.hole a P) (3+2*n+3+1) (k+1)+
      space (joint a k P (3+2*n+3)).q+gap (joint a k P (3+2*n+2))+
      gap (joint a k P (3+2*n+1)))%2 := by unfold rem Trio.left;omega
  obtain ⟨u,v,o,_⟩:=first
  by_cases j : i=3+2*n+2
  · rw [j] at high
    refine read (b':=false) n (fun j l u=>d _ l (by omega)) ?_
    rw [parity]
    exact mark h (w _ (by omega) (by omega)) (w _ (by omega) (by omega)) (d _ (by omega) (by omega)) l high
  refine darkRead n u (by omega) o (fun j l u=>w _ l (by omega)) high d ?_
  rw [parity,←l]
  exact openOrbit h (w _ (by omega) (by omega)) (w _ (by omega) (by omega)) (w _ (by omega) (by omega))

#print axioms dawn
end Dawn

end
end Screen.DuoPass.FifthHigh
