import EightEndFull
import EightHeadNextReadGate
namespace Interval.Eight.Next
open Rim
noncomputable section
variable {a x : Nat} {P : Board}
set_option maxHeartbeats 1300000

namespace End.Full
variable (s : Full a P)
include s

/-- Once B₆ is absent, all points high enough to escape a high move
would require B₆ as predecessor. -/
theorem bound (l:a-6≤x) (u:x<a) (g:pop P (a+6) (a+(a-16))=0) :
    ∀ z, cut a 8 P x z → z<a+x := by
  have :=s.lo
  have no (z) (b:a+6≤z) (e:z<a+(a-16)) : ¬P z:=by
    intro p
    rw [popAdd _ (j:=z) b (by omega),
      popAdd _ (l:=z) (j:=z+1) (by omega) (by omega),
      popfull (l:=z) (r:=z+1) (by intro y i j;exact (show z=y by omega) ▸ p)] at g
    omega
  intro z p
  by_cases k:z<a+x
  · exact k
  have :=p.2;unfold D at this
  exact False.elim (no (a+6) (by omega) (by omega)
    (s.f.2.2 _ p.1 _ (.inr (by omega)) (by unfold D;omega)))

theorem ends (w : goodAt a 8 (Fedge a) P x) (l:a-8≤x) (u:x<a) :
    pop P (a+6) (a+(a-16))=0 ∧ a-2≤x := by
  have lo:=s.lo
  by_cases e:a-2≤x
  · exact ⟨s.vacant w (by omega) u,e⟩
  have eq:=s.high w l (by omega)
  have cap:=s.bound (by omega) u (s.vacant w (by omega) u)
  have n:=(removed lo s.odd (Front.cutAt s.f (Nat.zero_le x))
    (by intro z p;have :=cap z p;omega) (by
      intro z v r
      exact ⟨fun p j=>p.2 (.inl (by omega)),fun h=>⟨s.fill _ (by omega) (.inr v),
        by unfold D;omega⟩⟩)).mp w.2
  have :=s.oddGround w u
  omega

theorem lowStage (l:x<7) : Stage a (cut a 8 P x) := by
  have :=s.lo
  refine ⟨Front.cutAt s.f (Nat.zero_le x),?_,?_,?_⟩
  · intro z p;have :=p.2;unfold D at this;omega
  · intro z i j p;have :=p.2;unfold D at this;omega
  intro z i j
  exact ⟨s.fill _ (by omega) (.inr i),by unfold D;omega⟩

theorem highStage (g:pop P (a+6) (a+(a-16))=0) (l:a-2≤x) (u:x<a) :
    Stage a (cut a 8 P x) := by
  have :=s.lo
  refine ⟨Front.cutAt s.f (Nat.zero_le x),?_,?_,?_⟩
  · intro z p;have :=s.bound (by omega) u g z p;omega
  · intro z i j p
    rw [popAdd _ (j:=z) i (by omega),
      popAdd _ (l:=z) (j:=z+1) (by omega) (by omega),
      popfull (l:=z) (r:=z+1) (by intro y i j;exact (show z=y by omega) ▸ p.1)] at g
    omega
  intro z i j
  exact ⟨s.fill _ (by omega) (.inr i),by unfold D;omega⟩

end End.Full

theorem localFrom (lo:31≤a) (odd:a%2=1) (law:Law a) :
    Local a 8 (Fedge a) (track a) a allPts (gTrig a) where
  below P f:=by
    have s : End.Full a P:=⟨lo,odd,⟨f.1.1,by intro x l;omega,f.1.2.2⟩,f.1.2.1⟩
    obtain ⟨m,v⟩:=Cube.view a (slide a allPts P)
    rw [moves lo v law (fun _ l=>s.lowStage l)
      (fun g _ l u=>s.highStage g l u) s.count s.fill,or_iff_right s.quiet]
    constructor
    · rintro ⟨x,u,w⟩
      by_cases l:x<7
      · exact .inl ⟨x,l,w⟩
      rcases s.f.1 x w.1 with b|b
      · exact False.elim (s.middle (by omega) b w)
      obtain ⟨g,i⟩:=s.ends w b u
      exact .inr ⟨g,x,i,u,w⟩
    rintro (⟨x,l,w⟩|⟨_,x,_,u,w⟩)
    · exact ⟨x,by omega,w⟩
    exact ⟨x,u,w⟩
  strip _ _ _ h _:=False.elim (h trivial)

#print axioms End.Full.before
#print axioms End.Full.ends
#print axioms localFrom
end
end Interval.Eight.Next
