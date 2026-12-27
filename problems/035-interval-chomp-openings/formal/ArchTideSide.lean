import ArchTideRight
namespace Current.Wide.Arch
open Interval Watch
noncomputable section
variable {a c k n i j r h g m u t x y b : Nat} {P Q : Pos}
namespace Tide
open Profile CapeRead Relay Cape Bank
set_option maxHeartbeats 1800000
theorem Deep.tipAt (s : Size a c k n) (h : Deep a c k n P)
    (d : x=3*a+k+1 ∨ x=2*a+(n-2)) :
    tip a (duo a c P (3*a+1) x)=right := by
  have :=s.sum;have :=s.offset;have :=s.wide;have :=s.big
  simp only [tip,right,Tip.mk.injEq]
  all_goals repeat' apply And.intro
  all_goals first | apply h.yes | apply h.no
  all_goals try unfold D
  all_goals omega

theorem Deep.lastOn (s : Size a c k n) (v : Portable a c k n) (h : Deep a c k n P)
    (g : P (4*a-2)) : Answer a c P (3*a+1) (2*a+(n-2)) := by
  have :=s.sum;have :=s.offset;have :=s.wide;have :=s.big
  refine ⟨h.allQ _ (by omega) (by omega),⟨h.row _ (by omega) (by omega),by unfold D;omega⟩,
    v ((h.toReady.keep s (by omega)).keep s (by omega)) ?_ ?_⟩
  · intro y p;have :=h.bound _ p.1.1;have :=p.2;unfold D at this;omega
  intro r m d z
  rw [h.tipAt s (.inr rfl),Quay.blankEnd r]
  · apply atEnd
    · simp only [joint,behindH,Joint.mk.injEq]
      refine ⟨offB.mpr fun p=>p.2 (by unfold D;omega),h.yes (by omega) (by unfold D;omega)
        (by unfold D;omega),onB.mpr ⟨⟨?_,by unfold D;omega⟩,by unfold D;omega⟩,
        h.yes (by omega) (by unfold D;omega) (by unfold D;omega)⟩
      rw [show 3*a+k+(3+2*m+3)=4*a-2 by omega];exact g
    · simp only [joint,lastN,Joint.mk.injEq]
      all_goals repeat' apply And.intro
      all_goals first | apply h.yes | apply h.no
      all_goals try unfold D
      all_goals omega
    · simp only [joint,dropD,Joint.mk.injEq]
      all_goals repeat' apply And.intro
      all_goals first | apply h.yes | apply h.no
      all_goals try unfold D
      all_goals omega
    · simp only [joint,Profile.pair,Joint.mk.injEq]
      all_goals repeat' apply And.intro
      all_goals first | apply h.yes | apply h.no
      all_goals try unfold D
      all_goals omega
    intro i l u
    simp only [joint,first,Joint.mk.injEq]
    all_goals repeat' apply And.intro
    all_goals first | apply h.yes | apply h.no
    all_goals try unfold D
    all_goals omega
  intro i l u
  simp only [slot,lit,Slot.mk.injEq]
  all_goals repeat' apply And.intro
  all_goals first | apply h.yes | apply h.no
  all_goals try unfold D
  all_goals omega

theorem Deep.lastOff (s : Size a c k n) (w : n<k) (v : Portable a c k n)
    (h : Deep a c k n P) (g : ¬P (4*a-2)) :
    Answer a c P (3*a+1) (3*a+k+1) := by
  have :=s.sum;have :=s.offset;have :=s.wide;have :=s.big;have :=s.odd
  refine ⟨h.allQ _ (by omega) (by omega),⟨h.allQ _ (by omega) (by omega),by unfold D;omega⟩,
    v ((h.toReady.keep s (by omega)).keep s (by omega)) ?_ ?_⟩
  · intro y p;have :=h.bound _ p.1.1;have f:=p.2;have d:=p.1.2;unfold D at f d;omega
  intro r m d z
  obtain ⟨r,rfl⟩:∃ u,r=u+1:=⟨r-1,by omega⟩
  rw [h.tipAt s (.inl rfl),fullTail r]
  · apply twoFree (P:=P) (k:=3*a+k) m z
    · simp only [joint,gap,Joint.mk.injEq]
      all_goals repeat' apply And.intro
      all_goals first | apply h.yes | apply h.no
      all_goals try unfold D
      all_goals omega
    · simp only [joint,first,Joint.mk.injEq]
      refine ⟨h.yes (by omega) (by unfold D;omega) (by unfold D;omega),
        h.yes (by omega) (by unfold D;omega) (by unfold D;omega),
        offB.mpr fun p=>g ?_,h.yes (by omega) (by unfold D;omega) (by unfold D;omega)⟩
      rw [←show 3*a+k+(n-1)=4*a-2 by omega];exact p.1.1
    · simp only [joint,Profile.pair,Joint.mk.injEq]
      all_goals repeat' apply And.intro
      all_goals first | apply h.yes | apply h.no
      all_goals try unfold D
      all_goals omega
    · intro i l u
      simp only [joint,free,Joint.mk.injEq]
      refine ⟨h.yes (by omega) (by unfold D;omega) (by unfold D;omega),
        h.yes (by omega) (by unfold D;omega) (by unfold D;omega),?_,
        h.yes (by omega) (by unfold D;omega) (by unfold D;omega)⟩
      exact Bool.eq_iff_iff.mpr (by
        rw [onB,onB];exact ⟨fun p=>p.1.1,fun p=>⟨⟨p,by unfold D;omega⟩,by unfold D;omega⟩⟩)
    · have t:=h.odd
      rw [Rim.popAdd P (by omega : 3*a≤3*a+k+2) (by omega : 3*a+k+2≤4*a),
        popfull (fun y u l=>h.allQ _ u (by omega)),
        Rim.popAdd P (by omega : 3*a+k+2≤3*a+k+n) (by omega : 3*a+k+n≤4*a),
        pop0 (l:=3*a+k+n) (r:=4*a) (by intro i v d p;have :=h.bound _ p;omega)] at t
      omega
    rw [show 3*a+k+(n-1)=4*a-2 by omega];exact g
  intro i l u
  simp only [slot,both,Slot.mk.injEq]
  all_goals repeat' apply And.intro
  all_goals first | apply h.yes | apply h.no
  all_goals try unfold D
  all_goals omega
#print axioms Deep.lastOn
#print axioms Deep.lastOff
end Tide
end
end Current.Wide.Arch

