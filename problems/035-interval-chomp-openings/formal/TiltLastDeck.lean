import TiltLastRed
namespace Screen.DuoPass.FifthHigh
open Interval Layers Current.Wide.Arch
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
namespace Tilt
open UpperShelf
open Screen.Coast
variable {a c k m n r i j l t u v x y z b : Nat} {P Q R : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 4200000



open ZeroRead

def pack : List (Nat × Nat) :=
  [(888,1),(431,0),(938,1),(432,1),(430,0),(890,0),(453,1),(140,0),(429,1),(124,1),(452,0),(895,0)]

theorem packStep {u v : Joint}
    (t : (x,(i+gap v+gap u)%2) ∈ pack) (p : u ∈ glyphs) (q : v ∈ glyphs) :
    (stride u v x,i%2) ∈ pack := by
  have ok : (pack.all fun r => glyphs.all fun u => glyphs.all fun v =>
    decide ((stride u v r.1,(r.2+gap v+gap u)%2) ∈ pack))=true := by decide +kernel
  have h:=List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp ok _ t) _ p) _ q
  rw [show ((i+gap v+gap u)%2+gap v+gap u)%2=i%2 by omega] at h
  exact of_decide_eq_true h

theorem packEnd {u v w : Joint}
    (t : (x,(gap w+gap v+gap u)%2) ∈ pack)
    (p : u ∈ glyphs) (q : v ∈ glyphs) (r : w ∈ glyphs)
    (f : w.q=false) :
    doneAt u v w Profile.right x=1 := by
  have ok : (pack.all fun r => glyphs.all fun u => glyphs.all fun v => glyphs.all fun w =>
    if w.q=false ∧ (gap w+gap v+gap u)%2=r.2 then
      doneAt u v w Profile.right r.1 == 1 else true)=true := by decide +kernel
  have h:=List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp ok _ t) _ p) _ q) _ r
  simpa only [f,and_self,↓reduceIte,beq_iff_eq] using h

theorem packRead (n : Nat) (q : ¬ P (3*a+1))
    (f : ∀ i, 1≤i → i≤3+2*n → joint a k P i ∈ glyphs)
    (h : (x,weight a k P (3+2*n)%2) ∈ pack) :
    CrestRead.inside (joint a k P) Profile.right n x=1 := by
  induction n generalizing x with
  | zero =>
    rw [CrestRead.inside]
    refine packEnd ?_ (f 3 (by omega) (by omega)) (f 2 (by omega) (by omega))
      (f 1 (by omega) (by omega)) (offB.mpr q)
    have e : weight a k P 0=0 := by
      unfold weight;rw [pop0 (by intros;omega),pop0 (by intros;omega)]
    rw [show 3+2*0=0+1+1+1 by omega,growW,growW,growW,e,Nat.zero_add] at h
    exact h
  | succ n ih =>
    rw [CrestRead.inside]
    refine ih (fun i l u=>f i l (by omega)) ?_
    rw [show 3+2*(n+1)=3+2*n+1+1 by omega,growW,growW] at h
    exact packStep h (f _ (by omega) (by omega)) (f _ (by omega) (by omega))

structure Deck (a c k m : Nat) (P : Board) : Prop where
  f : Ready a c P
  cap : ∀ z,P z → z<4*a
  q : P (3*a)
  one : ¬ P (3*a+1)
  d : ∀ i, i<a → (P (2*a+i) ↔ i<k+(m-1))
  tail : ∀ i,m-2≤i → i≤m → P (3*a+i)
  gone : ∀ i,m-2≤i → i≤m → ¬P (3*a+k+i)

theorem Deck.drop (s : Bounds a c k m) (d : Deck a c k m P)
    (b : Bool) (mid : ∀ i, m<i → i≤k → (P (3*a+i) ↔ b=false ∨ i≠m+1))
    (t : weight a k P m%2=(!b).toNat) : Loss a c off P := by
  have :=s.w;have :=s.l;have :=s.sum;have :=s.offset
  have low (i) (v : i≤k) := (d.d i (by omega)).mpr (by omega)
  refine check s (if b then .dent else .full) d.f (low 0 (by omega)) d.q d.cap
    (fun i l u=>⟨?_,low i u⟩) ?_
  · rw [mid i l u];cases b <;> simp [ZeroRead.Lane.atV]
  intro n r
  have close (i) (l : m-1≤i) (u : i≤m) : joint a k P i=lost true := by
    simp only [joint,lost,Joint.mk.injEq,onB,offB]
    exact ⟨d.tail i (by omega) u,low _ (by omega),d.gone i (by omega) u,
      by rw [Nat.add_assoc,d.d _ (by omega)];omega⟩
  have y : joint a k P (3+2*n+1)=crown true := by
    simp only [joint,crown,Joint.mk.injEq,onB,offB]
    exact ⟨d.tail _ (by omega) (by omega),low _ (by omega),d.gone _ (by omega) (by omega),
      by rw [Nat.add_assoc,d.d _ (by omega)];omega⟩
  refine packRead n d.one (fun i l u=>glyphAt (low _ (by omega)) ?_) ?_
  · rw [Nat.add_assoc,d.d _ (by omega)];omega
  rw [←r,growW,growW,growW,y,close _ (by omega) (by omega),close _ (by omega) (by omega)] at t
  rw [header,close _ (by omega) (by omega),close _ (by omega) (by omega),y]
  cases b
  · simp [lost,crown,gap,space] at t
    rw [show weight a k P (3+2*n)%2=0 by omega]
    decide +kernel
  simp [lost,crown,gap,space] at t
  rw [show weight a k P (3+2*n)%2=1 by omega]
  decide +kernel
#print axioms Deck.drop

end Tilt
end
end Screen.DuoPass.FifthHigh

