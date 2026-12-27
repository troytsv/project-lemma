import NearLineMiddleAnchorGapHit
namespace NearPass.Anchor.Gap
open Interval NearRim Band Hall Pen
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q : Board}
set_option maxHeartbeats 1000000

theorem branch (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (hh : HallLaw a c) (sl : ShortLaw a c) (tl : TwoRowsLaw a c) (ol : OriginLaw a c)
    (f : Branch a c h P) (big : h=c-4 → Dart a c 2 P)
    (small : h<c-4 → won a c (cut a c P (2*a-1))) : Loss a c off P := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  by_cases v : h≤4
  · exact f.three s ll hl hh sl v
  refine solve (fun Q=>Branch a c h Q ∧ (h=c-4 → Dart a c 2 Q) ∧
    (h<c-4 → won a c (cut a c Q (2*a-1)))) ?_ ⟨f,big,small⟩
  rintro Q ⟨g,d,r⟩
  have := g.low;have := g.high;have := g.eb
  refine ⟨fun z q=>by have := g.roof _ q;omega,g.quiet s ll hl,?_⟩
  intro i b p
  by_cases y : 2*a≤i
  · exact .inl (meetC s hh g.toFrame (fun z q=>by have := g.roof _ q;omega)
      g.eb g.ec (g.b0 s) g.c0 y p)
  by_cases z : i=a
  · subst i
    exact .inl (LowC.pure0 s hh g.toFrame (fun z q=>by have := g.roof _ q;omega) g.eb p)
  by_cases l : i=2*a-1
  · subst i;left
    by_cases t : h=c-4
    · exact g.arcTwo s ll hl tl ol (d t) (g.regular t)
    exact r (by omega)
  by_cases e : i=a+(c-3)
  · subst i;exact .inl (g.edgeLoss s ll hl hh p)
  by_cases m : i<a+3
  · obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le b
    have t : T a Q i=1 := popSingle (by omega) (by omega) g.c0
      (by intro z j u w;have n : z≠2*a+1 := fun t=>g.c1 (t ▸ w);omega)
    exact .inl (LowC.hitLow s ll g.toFrame (g.shortB s) (by omega) (g.endH s)
      g.last (by omega) p (g.b1 s) g.c0 (.inr (by omega)))
  by_cases j : h=c-4 ∧ a+k a c+2≤i ∧ i<2*a-3
  · rcases g.swipe s j.1 j.2.1 j.2.2 p (d j.1) with w|⟨z,q,u,m⟩
    · exact .inl w
    exact .inr ⟨z,q,u,fun _=>m,fun _=>by omega⟩
  exact .inl (g.hit s ll hl hh sl (by omega) (by omega) (by omega) p e (by intros;omega))

theorem branchTwo (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (hh : HallLaw a c) (sl : ShortLaw a c) (tl : TwoRowsLaw a c) (ol : OriginLaw a c)
    (f : Branch a c h P) (d : Dart a c 2 P) (e : H a c P 2%2=0) : Loss a c off P :=
  branch s ll hl hh sl tl ol f (fun _=>d) (fun _=>f.arcTwo s ll hl tl ol d e)

#print axioms branchTwo
end
end NearPass.Anchor.Gap
