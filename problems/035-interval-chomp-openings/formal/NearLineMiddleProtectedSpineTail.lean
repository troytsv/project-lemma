import NearLineMiddleProtectedSpineThrough
namespace NearPass.SpineBand
open Interval NearRim Hall Band
noncomputable section
variable {a c i j t b l m r x y z d w v h q : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

theorem tailLaw (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c) : TailLaw a c := by
  have := s.width;have := s.offset
  have tw : TwoRowsLaw a c := twoRowsLaw s ll hl
  have pl := protectedLaw s ll hl (hallLaw s ll hl)
  intro h r P u
  refine Anchor.solve (Tail a c h r) (fun Q g=>⟨fun _ p=>by have := g.bound s _ p;omega,
    g.free s ll hl,?_⟩) u
  intro x l p
  have := g.limits s
  by_cases lo : x<2*a
  · obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le l
    exact .inl (bReply s ll hl tw g (by omega) p)
  by_cases z : x=2*a
  · subst x;exact .inl (fun L=>(recursion.mp L).2 ⟨_,(tailZero s tw g).1⟩)
  by_cases o : x=2*a+1
  · subst x;exact .inl (fun L=>(recursion.mp L).2 ⟨_,(tailZero s tw g).2⟩)
  rcases g.roof x p with low|far
  · by_cases e : x=2*a+(h-1)
    · exact .inl (tailE s pl g (i:=c-1) (.inl ⟨e,rfl⟩))
    obtain ⟨z,l,w,k,q,t,pos⟩:=g.aligned.mate p (by omega) (by omega) (by omega)
    exact Anchor.again q t (by omega) (by omega) (by omega) pos (g.paired s l w (by omega))
  exact .inl (tailE s pl g (i:=h-1) (.inr ⟨far,rfl⟩))

#print axioms tailLaw
end
end NearPass.SpineBand
