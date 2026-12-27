import CoastPassTidePlay
import GapPassPair
namespace Screen.Coast
open Interval Layers Current.Wide.Arch
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
variable {a c k n i j r x y z t b v : Nat} {P Q R : Board}
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000
namespace Tide

theorem dual (s:Bounds a c k n) (f:Room a c (4*a+1) P)
    (one:P (4*a+1)) (b:P (5*a)) (b':P (5*a+1)) : Answer a c P (3*a+2) (3*a+n) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have g:Room a c (3*a) P:=⟨f.toReady,fun z l u=>f.haveAt _ l (by omega)⟩
  refine ⟨f.haveAt _ (by omega) (by omega),⟨f.haveAt _ (by omega) (by omega),by unfold D;omega⟩,
    GapPass.pair s (CrestPass.kept s.toSize g (by omega) (by omega)) ?_ ?_⟩
  · intro z l;unfold duo cut D;rw [and_iff_right (f.haveAt (3*a+z) (by omega) (by omega))];omega
  intro z;unfold duo cut D
  refine ⟨by intro h;have :=h.1.2;have :=h.2;omega,fun h=>⟨⟨?_,by omega⟩,by omega⟩⟩
  rcases (by omega : z=0 ∨ z=1 ∨ z=a ∨ z=a+1) with w|w|w|w
  · exact f.haveAt _ (by omega) (by omega)
  · rwa [w]
  · rwa [show 4*a+z=5*a by omega]
  rwa [show 4*a+z=5*a+1 by omega]

theorem join (s:Bounds a c k n) (f:Room a c (4*a+1) P) (l:2≤i) (u:i≤n) (e:i%2=0)
    (edge:i=2 ∨ i=n → ¬P (5*a))
    (par:i<n → pop P (4*a+k+i+1) (5*a+1)%2=0) :
    Answer a c P (3*a+i) (3*a+1) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have g:Room a c (3*a) P:=⟨f.toReady,fun z l u=>f.haveAt _ l (by omega)⟩
  let R:=duo a c P (3*a+i) (3*a+1)
  have f':Room a c (3*a) R:=CrestPass.kept s.toSize g (by omega) (by omega)
  have eq (z) (d:z≤a) : R (3*a+z) ↔ z≠1 ∧ z≠i:=by
    unfold R duo cut D;rw [and_iff_right (f.haveAt (3*a+z) (by omega) (by omega))];omega
  have top (z) (p:R z) : z≤4*a ∨ 4*a+k+i<z ∧ z≤5*a:=by
    have v:=p.1.2;have w:=p.2;unfold D at v w;omega
  have ct : pop R (4*a+k+i+1) (5*a+1)%2=0:=by
    by_cases d:i=n
    · subst i
      rw [pop0 (by intro z l u p;exact edge (.inr rfl) (by rw [show 5*a=z by omega];exact p.1.1))]
    rw [popEq (Q:=P)]
    · exact par (by omega)
    intro z l u;exact ⟨fun v=>v.1.1,fun v=>⟨⟨v,by unfold D;omega⟩,by unfold D;omega⟩⟩
  refine ⟨f.haveAt _ (by omega) (by omega),⟨f.haveAt _ (by omega) (by omega),by unfold D;omega⟩,?_⟩
  by_cases r:i=2 ∨ i=n
  case neg =>
    exact GapPass.Wing.loss (P:=R) (i:=i) s ⟨f',by omega,eq,top,ct⟩
  have no : ¬R (5*a):=fun h=>edge r h.1.1
  let T:Board:=fun z=>R z ∧ 4*a+k+i<z ∧ z<5*a
  have union:R=DuoPass.augment (GapPass.short a R) T:=by
    funext z;apply propext
    refine ⟨fun x=>?_,fun t=>t.elim (fun u=>u.1) (fun u=>u.1)⟩
    have ne:z≠5*a:=fun d=>no (d ▸ x)
    rcases top z x with w|w
    · exact .inl ⟨x,w⟩
    exact .inr ⟨x,by omega⟩
  change Loss a c off R
  rw [union]
  refine DuoPass.Y.rise (i:=i) s ⟨GapPass.shorten f',l,u,?_,?_,fun _ p=>p.2⟩
    (fun _ p=>p.2) ?_
  · intro z l;unfold GapPass.short;rw [eq _ (by omega)];omega
  · exact ⟨by rw [show 4*a=3*a+a by omega];exact (eq _ (by omega)).mpr (by omega),by omega⟩
  rw [grow _ (by omega),bit0 no,Nat.add_zero] at ct
  rw [popEq (Q:=R) (by intro z l u;exact and_iff_left (by omega))];exact ct

end Tide

theorem pGuard (s:Bounds a c k n) (f:Room a c (4*a+1) P) (l:2≤i) (u:i≤n) (e:i%2=0)
    (one:P (4*a+1)) (tip:P (5*a) → P (5*a+1))
    (par:i<n → pop P (4*a+k+i+1) (5*a+1)%2=0) : ¬Loss a c off (cut a c P (3*a+i)) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  intro h
  by_cases b:(i=2 ∨ i=n) ∧ P (5*a)
  · have z:=Tide.dual s f one b.2 (tip b.2)
    rcases b.1 with rfl|rfl
    · exact z.reject ⟨z.1,h⟩
    exact (z.flip (by unfold D;omega)).reject ⟨(z.flip (by unfold D;omega)).1,h⟩
  have z:=Tide.join s f l u e (fun e d=>b ⟨e,d⟩) par
  exact z.reject ⟨z.1,h⟩
#print axioms pGuard
end
end Screen.Coast
