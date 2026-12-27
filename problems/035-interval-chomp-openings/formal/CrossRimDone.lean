import CrossToggle
namespace Screen.Coast.Cross
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast Screen.Coast.Narrow
noncomputable section
variable {a c k n m i j r x y z t b s u v : Nat} {P Q W : Board}
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000

open Screen.DuoPass Screen.DuoPass.FifthHigh

theorem RimRow.loss (s : Bounds a c k n) (h:RimRow a c k n i P) : Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l;have :=h.l;have :=h.u
  by_cases b:P (5*a)
  case neg =>exact h.plain s b
  refine recursion.mpr ⟨id,?_⟩
  rintro ⟨x,p,d⟩
  by_cases u : 4*a<x
  · by_cases e:x=5*a
    · subst x
      have r:=h.e
      rw [grow _ (by omega),bit1 b] at r
      obtain ⟨y,l,g,t⟩:=popPoint (show pop P (4*a+k+i+1) (5*a)≠0 by omega)
      exact ((h.exchange s b (by omega) g t).flip (by unfold D;omega)).reject ⟨p,d⟩
    have :=h.top _ p
    exact (h.exchange s b u (by omega) p).reject ⟨p,d⟩
  by_cases t:x=4*a
  · subst x;exact h.atTop s ⟨p,d⟩
  by_cases low:x<3*a ∨ 3*a+n<x
  · exact h.switch s b (by omega) low ⟨p,d⟩
  by_cases z:x=3*a
  · subst x
    refine (CoastPass.zero s.toSize s.e (b:=3*a+1) ⟨h.f.toReady,?_⟩ (by omega)).reject ⟨p,d⟩
    intro y l v;by_cases u : y<3*a
    · exact h.f.haveAt _ l u
    rw [show y=3*a by omega];exact p
  obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 3*a≤x)
  have :=(h.q _ (by omega)).mp p
  have eq : duo a c P (3*a+j) (3*a+(n+1))=duo a c (GapPass.short a P) (3*a+j) (3*a+(n+1)) := by
    funext z;apply propext
    refine ⟨fun t=>⟨⟨⟨t.1.1,?_⟩,t.1.2⟩,t.2⟩,fun t=>⟨⟨t.1.1.1,t.1.2⟩,t.2⟩⟩
    have :=h.top _ t.1.1;have v:=t.2;unfold D at v;omega
  have l:=Y.center (j:=j) s (h.core s) (by omega) (by omega) (by omega) (by omega)
  rw [←eq] at l
  exact (recursion.mp d).2 ⟨_,⟨(h.q (n+1) (by omega)).mpr (by omega),by unfold D;omega⟩,l⟩

theorem firstReply (s:Bounds a c k n) (f:Room a c (4*a+1) P)
    (l:2≤i) (u:i≤n) (e:pop P (4*a+k+i+1) (5*a+1)%2=0) :
    Answer a c P (3*a+i) (3*a+1) := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l
  have g : Room a c (3*a) P := ⟨f.toReady,fun z l u=>f.haveAt _ l (by omega)⟩
  refine ⟨f.haveAt _ (by omega) (by omega),⟨f.haveAt _ (by omega) (by omega),by unfold D;omega⟩,
    RimRow.loss (i:=i) s ⟨CrestPass.kept s.toSize g (by omega) (by omega),l,u,?_,?_,?_⟩⟩
  · intro z t;unfold duo cut D;rw [and_iff_right (f.haveAt _ (by omega) (by omega))];omega
  · intro z p;have v:=p.1.2;have t:=p.2;unfold D at v t;omega
  rw [popEq (Q:=P) (by intro z l u;exact ⟨fun t=>t.1.1,fun t=>⟨⟨t,by unfold D;omega⟩,by unfold D;omega⟩⟩)]
  exact e

#print axioms RimRow.loss
#print axioms firstReply

end
end Screen.Coast.Cross
