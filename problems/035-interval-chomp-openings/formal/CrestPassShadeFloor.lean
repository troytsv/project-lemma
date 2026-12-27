import CrestPassShadeTop
namespace Screen.DuoPass.FifthHigh
open Interval Layers Current.Wide.Arch
noncomputable section
variable {a c r m i b j x y k u v : Nat} {P : Board}
set_option maxHeartbeats 1500000
open Current.Wide.Arch.CrestPass
open Screen.Coast

open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
open Current Current.Wide.Crest Current.Wide.Arch.CrestWord
set_option maxRecDepth 5000
namespace Shade
open Lake (Context blank takeOne takeTwo stepAt Glyph Ripple Line rightLine sideLine darkLine glyph)
variable {h n t j : Nat}


variable {Q : Board}
structure State (a c k m h r b : Nat) (Q P : Board) : Prop where
  f : Ready a c P
  u : r≤m
  wave : Ripple (fun j=>P (3*a+k+j)) h r
  d : ∀ x, 2*a≤x → x<3*a → (P x ↔ x≤2*a+k+r)
  run : Run Q b
  bw : b+4≤h
  q : ∀ j, j≤k → (P (3*a+j) ↔ Q j)
  top : ∀ j, r<j → j≤m → ¬P (3*a+k+j)
  cap : ∀ x, P x → 4*a≤x → 4*a+k+(b+2)≤x ∧ x<4*a+k+h
  ev : ys a k P%2=0

variable (s : Bounds a c k m) (B : State a c k m h r b Q P)
include s B

def trim (a : Nat) (P : Board) : Board := fun x=>P x ∧ x<4*a

theorem State.floor : Loss a c off (trim a P) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  have :=B.run.lo;have :=B.bw;have :=B.u;have :=B.wave.lo;have :=B.wave.hi
  have f : Ready a c (trim a P) := by
    refine ⟨⟨fun y p=>B.f.ok.1 y p.1,?_⟩,fun x l u=>⟨B.f.gen _ l u,by omega⟩⟩
    rintro y ⟨p,d⟩ x g u t
    exact ⟨B.f.ok.2 _ p x g u t,by omega⟩
  have d (j) (u : j<a) : trim a P (2*a+j) ↔ j≤k+r := by
    rw [trim,B.d _ (by omega) (by omega)];omega
  have q (j) (u : j≤k) : trim a P (3*a+j) ↔ Q j := by
    rw [trim,B.q _ u];exact and_iff_left (by omega)
  have g (j) (u : j≤m) : trim a P (3*a+k+j) ↔ P (3*a+k+j) := and_iff_left (by omega)
  refine check (w:=.base) (p:=Lake.blank) s f (fun _ h=>h.2)
    ((d 0 (by omega)).mpr (by omega)) ((q 0 (by omega)).mpr B.run.zero)
    (by omega) B.u B.wave.en (rightLine s ?_) (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro j l u;rw [slotBoth,q _ u,B.run.hi _ (by omega),d _ (by omega)];omega
  · intro j l u
    simp only [joint,Lake.blank,Joint.mk.injEq,onB,offB]
    rw [q _ (by omega),B.run.hi _ (by omega),d _ (by omega),g _ u,Nat.add_assoc (2*a) k,d _ (by omega)]
    exact ⟨by omega,by omega,B.top _ l u,by omega⟩
  apply Good.change (w:=.pairs)
  · refine plain B.run B.wave B.bw ?_
    intro j l u;exact glyph (q _ (by omega)) (by rw [d _ (by omega),iff_true];omega) (g _ (by omega))
      (by rw [Nat.add_assoc,d _ (by omega),iff_true];omega)
  · intro j u;exact List.mem_cons_of_mem (.base,Lake.blank,Lake.blank) u
  exact fun _ u=>u

theorem State.clear (l : x<4*a) (gone : ∀ y, P y → 4*a≤y → D a c x y) :
    ¬goodAt a c off P x := by
  have t : cut a c P x=cut a c (trim a P) x := by
    funext y;apply propext
    exact ⟨fun p=>⟨⟨p.1,Nat.lt_of_not_ge (fun d=>p.2 (gone _ p.1 d))⟩,p.2⟩,fun p=>⟨p.1.1,p.2⟩⟩
  rintro ⟨p,d⟩
  exact (Interval.recursion.mp (State.floor s B)).2 ⟨_,⟨p,l⟩,by rwa [←t]⟩

#print axioms State.floor


end Shade
end
end Screen.DuoPass.FifthHigh

