import CrestPassSettle
namespace Current.Wide.Arch.CrestPass
open Interval Watch Profile CrestRead
noncomputable section
variable {a c k n r m i j x y s b : Nat} {P : Pos}
set_option maxRecDepth 5000
set_option maxHeartbeats 1500000

def spare : List (Nat × Nat) := [(177,1),(176,0),(179,0),(691,0)]

theorem capHeads : (rim.all fun p => glyphs.all fun u => glyphs.all fun w =>
    let h := p.2 + space u.q + gap w
    if h ≤ 1 ∧ u.h = false then
      decide ((openAt u behindH w p.1,1-h) ∈ spare)
    else true) = true := by decide +kernel

theorem capCycle : (spare.all fun p => glyphs.all fun u => glyphs.all fun v =>
    if gap u + gap v ≤ p.2 ∧ u.q = true then
      decide ((stride u v p.1,p.2-(gap u+gap v)) ∈ spare)
    else true) = true := by decide +kernel

theorem capEnd : (spare.all fun p => glyphs.all fun u => glyphs.all fun v =>
    glyphs.all fun w =>
      if u.q && !w.q && gap u + gap v + space w.h == p.2 then
        doneAt u v w ⟨true,true,true⟩ p.1 == 1
      else true) = true := by decide +kernel

theorem capFirst {u w : Joint} (h : (s,b) ∈ rim)
    (hu : u ∈ glyphs) (hw : w ∈ glyphs)
    (d : b + space u.q + gap w + x = 1) (c : u.h = false) :
    (openAt u behindH w s,x) ∈ spare := by
  have t := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    capHeads _ h) _ hu) _ hw
  rw [←d,ite_eq_left (And.intro (Nat.le_add_right _ _) c), decide_eq_true_eq,
    Nat.add_sub_cancel_left] at t
  exact t

theorem capNext {u v : Joint}
    (h : (s,x + (gap u + gap v)) ∈ spare) (hu : u ∈ glyphs) (hv : v ∈ glyphs)
    (yes : u.q=true) :
    (stride u v s,x) ∈ spare := by
  have t := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    capCycle _ h) _ hu) _ hv
  simp only [ite_eq_left (And.intro (Nat.le_add_left _ _) yes),decide_eq_true_eq,Nat.add_sub_cancel] at t
  exact t

theorem capFinal {u v w : Joint}
    (h : (s,gap u + gap v + space w.h) ∈ spare)
    (hu : u ∈ glyphs) (hv : v ∈ glyphs) (hw : w ∈ glyphs) (miss : w.q = false) (yes : u.q=true) :
    doneAt u v w ⟨true,true,true⟩ s = 1 := by
  have t := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp capEnd _ h) _ hu) _ hv) _ hw
  simpa only [yes,miss,Bool.not_false,BEq.rfl,Bool.and_self,↓reduceIte,beq_iff_eq] using t

theorem capIn (m : Nat)
    (f : ∀ j, 1≤j → j≤3+2*m → joint a k P j ∈ glyphs)
    (miss : ¬P (3*a+1)) (odd : ∀ j, 3≤j → j≤3+2*m → j%2=1 → P (3*a+j))
    (h : (s,remains a k P (3+2*m)) ∈ spare) :
    inside (joint a k P) ⟨true,true,true⟩ m s = 1 := by
  induction m generalizing s with
  | zero =>
    rw [inside]
    apply capFinal _ (f 3 (by omega) (by omega)) (f 2 (by omega) (by omega))
      (f 1 (by omega) (by omega)) (offB.mpr miss) (onB.mpr (odd 3 (by omega) (by omega) (by omega)))
    have e : remains a k P 1 = space (joint a k P 1).h := by
      unfold remains
      rw [grow _ (by omega : k+1≤k+1),pop0 (by intro j u v;omega),
        pop0 (by intro j u v;omega)]
      simp only [joint,Nat.add_assoc,spaceInk,Nat.zero_add]
    rw [show 3+2*0=1+1+1 by omega,follows _ _ _ (by omega),follows _ _ _ (by omega),e] at h
    simpa only [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using h
  | succ m ih =>
    rw [inside]
    apply ih (fun j l u=>f _ l (by omega)) (fun j l u=>odd _ l (by omega))
    apply capNext _ (f _ (by omega) (by omega)) (f _ (by omega) (by omega)) (onB.mpr (odd _ (by omega) (by omega) (by omega)))
    rw [show 3+2*(m+1)=3+2*m+1+1 by omega,follows _ _ _ (by omega),
      follows _ _ _ (by omega)] at h
    rw [Nat.add_comm (gap _),← Nat.add_assoc]
    exact h

theorem mismatch (sz : Size a c k n) (ev : n%2=0) (w : n+3≤k)
    (f : Room a c (3*a) P) (q0 : P (3*a)) (q1 : ¬P (3*a+1)) (cap : ∀ y, P y → y≤4*a)
    (a0 : P (4*a)) (hn : ¬P (3*a+k+n))
    (qh : ¬P (3*a+(n-1))) (hh : P (3*a+k+(n-1)))
    (d : pop (hole a P) 2 (k+n) = 2)
    (odd : ∀ j, 3≤j → j<n-1 → j%2=1 → P (3*a+j)) :
    Loss a c off P := by
  have :=sz.sum; have :=sz.offset; have :=sz.big
  have few : pop (hole a P) (n+1) (k+1) ≤ 2 := by
    rw [Rim.popAdd _ (j:=n+1) (by omega) (by omega),
      Rim.popAdd _ (l:=n+1) (j:=k+1) (by omega) (by omega)] at d
    omega
  refine readBoard sz ev w f q0 cap few ?_
  intro m s e z g
  have h : joint a k P (3+2*m+2) = behindH := by
    rw [show 3+2*m+2=n-1 by omega,joint,offB.mpr qh,onB.mpr hh,
      onB.mpr (f.haveAt _ (by omega) (by omega)),onB.mpr (f.haveAt _ (by omega) (by omega))]
    rfl
  rw [onB.mpr a0,header,h]
  rw [←e] at z d hn
  rw [splitCount _ _ _ _ (by omega),h,show gap behindH=1 by decide] at d
  apply capIn m (fun j l u=>g j l (by omega)) q1 (fun j l u=>odd j l (by omega))
  exact capFirst z (g _ (by omega) (by omega)) (g _ (by omega) (by omega))
    (by omega) (offB.mpr hn)
#print axioms mismatch
end
end Current.Wide.Arch.CrestPass
