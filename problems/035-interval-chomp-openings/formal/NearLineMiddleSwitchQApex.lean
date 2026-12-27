import NearLineMiddleSwitchQBase
namespace NearPass.Index
open Interval NearRim Hall Band
noncomputable section
variable {a c i j t b l m r x y z d w v h q : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

open Fold Switch


theorem Crest.lose (s : Size a c) (tall : Tall a c) (fl : FlankLaw a c)
    (can : CanLaw a c) (run : RunLaw a c) (f : Crest a c t P) : Loss a c off P := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  apply Anchor.solve (Crest a c t) _ f
  intro Q g
  refine ⟨g.roof,fun _ l=>g.lower s fl run (by omega),?_⟩
  intro z l p
  by_cases v : z<2*a
  · exact .inl (fun m=>g.lower s fl run v ⟨p,m⟩)
  by_cases d : z<3*a-3
  · obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le (Nat.le_of_not_gt v)
    by_cases b : j<c-2
    · exact .inl (fun m=>g.lowC s can b ⟨p,m⟩)
    have ne := (g.fullC _ (by omega) d).mp p
    obtain ⟨_,k⟩:=g.cReply s (by omega : c-2≤j) (by omega) (by omega)
    exact .inl (fun m=>refute k.2 ⟨p,m⟩)
  by_cases e : z≤3*a
  · have m:=g.duet s tall
    rcases show z=3*a-3 ∨ z=3*a-2 ∨ z=3*a-1 ∨ z=3*a by omega with rfl|rfl|rfl|rfl
    · exact .inl (fun n=>refute m.1 ⟨p,n⟩)
    · exact .inl (fun n=>refute m.2 ⟨p,n⟩)
    · exact .inl (fun n=>g.xPair s ⟨p,n⟩)
    exact False.elim (g.zero p)
  obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le (show 3*a≤z by omega)
  by_cases u : j<c-2
  · exact g.lowD s tall (by omega) u p
  have b : j≠c-2:=fun eq=>g.pin (eq ▸ p)
  have :=g.noD s p (by omega) (g.roof _ p)
  have r : 3*a+j≠4*a-5:=fun eq=>g.noTip (eq ▸ p)
  obtain ⟨_,k⟩:=g.dReply s (by omega : c-1≤j) (by omega) (by omega)
  exact .inl (fun m=>refute k.2 ⟨p,m⟩)

theorem Chip.crest (s : Size a c) (f : Chip a c (a-4) 7 t false P)
    (o : Inner c t) : Crest a c t P := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.pos;have :=o.1;have :=o.2
  refine ⟨⟨f.toCore,by omega,f.stamp.not .p rfl,f.limit⟩,f.pos,o.1,o.2,f.stamp.has .z rfl,
    f.stamp.has .y rfl,f.stamp.has .x rfl,by simpa using f.top rfl,f.stamp.not .o rfl,?_,
    fun p=>(f.gap _ (by omega) (by omega)).mp p rfl,fun z l v=>(f.gap _ (by omega) v).mpr (by omega),?_⟩
  · intro z l v e
    rw [f.gap _ (by omega) (by omega),f.gap _ (by omega) (by omega)];omega
  intro d;rw [f.gap _ (by omega) (by omega),f.gap _ (by omega) (by omega)];omega

theorem apex (s : Size a c) (tall : Tall a c) (fl : FlankLaw a c)
    (can : CanLaw a c) (run : RunLaw a c) :
    (∀ t, Inner c t → LowDLaw a c (a-4) 7 t false) ∧
    (∀ t, ¬Inner c t → LowDLaw a c (a-4) 14 t false) := by
  refine ⟨?_,fun _ e=>lastMask s tall e⟩
  intro t e P f x _ _ p
  exact (recursion.mp ((f.crest s e).lose s tall fl can run)).2 ⟨_,p⟩

#print axioms Crest.lose
#print axioms apex
end
end NearPass.Index
