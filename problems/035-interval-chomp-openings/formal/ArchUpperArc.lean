import ArchUpperDuo
namespace Current.Wide.Arch
open Interval Watch
noncomputable section
variable {a c k n i j r h g m u t x y b : Nat} {P Q : Pos}
namespace Upper
open Profile CapeRead Relay
set_option maxHeartbeats 1800000
variable {d : Nat}

theorem Arc.reply (s : Size a c k n) (v : Portable a c k n) (p : Arc a c k n j g d P)
    (e : j%2=0) : Answer a c P (2*a+j) (3*a+d) := by
  have :=s.sum;have :=s.offset;have :=s.big;have :=s.wide
  have :=p.startD;have :=p.endD;have :=p.stopH;have :=p.choice
  refine p.toRoom.pairOn (by omega) (by omega) (by omega) (by omega) (by unfold D;omega)
    (v (P:=pair a c j d P) ((p.toReady.keep s (by omega)).keep s (by omega)) ?_ ?_)
  · intro y q
    by_cases h : 2*a≤y
    · have m:=(p.shape s h).mp q;unfold stayed at m;omega
    omega
  intro r m f u
  have z (i) (l : n<i) (b : i≤n+(0+2*r)) : slot a (pair a c j d P) i=lit := by
    simp only [slot,lit,Slot.mk.injEq]
    refine ⟨p.offP s (by omega) ?_,p.onP s (by omega) ?_⟩ <;>unfold stayed <;>omega
  rw [Quay.blankEnd r z]
  rcases p.choice with rfl|⟨rfl,w⟩
  · have t:tip a (pair a c j 0 P)=noQ := by
      simp only [tip,noQ,Tip.mk.injEq]
      all_goals repeat' apply And.intro
      all_goals first | apply p.onP s | apply p.offP s
      all_goals try unfold stayed
      all_goals omega
    have band : Band (joint a k (pair a c j 0 P)) j g:=
      ⟨fun _ x y=>p.vertical s x y,fun _ x _=>p.drop s x,fun _ x y=>p.horizontal s x y (by omega)⟩
    rw [t]
    rcases p.stopH with a₀|a₁
    · exact through m (by omega) (by omega) (band.trim (by omega))
    exact skipped m p.startD (by omega) e (band.trim (by omega))
      (p.gap s (by omega) (by omega) (by omega)) (p.gap s (by omega) (by omega) (by omega))
  have t:tip a (pair a c j 1 P)=right := by
    simp only [tip,right,Tip.mk.injEq]
    all_goals repeat' apply And.intro
    all_goals first | apply p.onP s | apply p.offP s
    all_goals try unfold stayed
    all_goals omega
  rw [t]
  exact firstGap m (p.vertical s (by omega) (by omega)) (p.drop s (by omega))
    (p.gap s (by omega) (by omega) (by omega)) (fun _ l r=>p.horizontal s (by omega) (by omega) (by omega))
#print axioms Arc.reply
end Upper
end
end Current.Wide.Arch

