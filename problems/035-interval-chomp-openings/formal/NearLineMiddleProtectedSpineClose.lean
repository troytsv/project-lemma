import NearLineMiddleProtectedSpinePairHigh
import NearLineMiddlePassBurstOdd
namespace NearPass.SpineBand
open Interval NearRim Hall Band
noncomputable section
variable {a c i j t b l m r x y z d w v h q : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

theorem longLaw (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (pk : Anchor.Spine.Law a c) (pen : Anchor.Pen.Law a c) : LongLaw a c := by
  have := s.width;have := s.offset;have := s.even
  have tw : TwoRowsLaw a c := twoRowsLaw s ll hl
  have pl := protectedLaw s ll hl (hallLaw s ll hl)
  have tl : TailLaw a c := tailLaw s ll hl
  intro P u
  refine Anchor.solve (Long a c) (fun Q g=>⟨fun _ p=>by have := g.roof _ p;omega,
    g.free s ll hl,?_⟩) u
  intro x l p
  by_cases h : 2*a+(c-2)≤x
  · exact mirror s g h p
  by_cases v : 2*a≤x
  · obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le v
    have ne : i≠c-3:= by rintro rfl;exact g.gap p
    by_cases e : i%2=0
    · exact .inl (longC s ll hl g (by omega) e)
    exact .inl (penC s pen g (by omega) (by omega))
  obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le l
  by_cases t : c-2≤i
  · exact .inl (longB s tw pl pk tl g t (by omega))
  by_cases sm : i=0 ∨ i%2=1
  · exact .inl (g.small s ll (by omega) sm)
  have near : ∀ z, 2*a≤z → z<2*a+i → Q z := fun _ _ _=>g.basic s (by omega) (by omega)
  by_cases o : T a (cut a c Q (a+i)) a%2=1
  · exact .inl (g.safeB s tw (by omega) (by omega) o)
  have ke : k a c=a+1-c := rfl
  have q := Fold.tally s (by omega) near
  have b : Fold.Burst a c i Q := ⟨g.toFrame,.inl (fun j _ h=>g.prefixB j h),by omega,by omega,
    by omega,fun _ _ _=>g.basic s (by omega) (by omega),near,by omega⟩
  refine .inl (fun e=>b.pass s ?_ ⟨p,e⟩)
  by_cases d : Q (3*a+(i-1))
  · exact .inl ⟨d,g.strip.sub (Nat.le_refl _) (by omega) rfl⟩
  refine .inr ⟨3*a+(i-2),by omega,by omega,by omega,
    g.strip.sub (Nat.le_refl _) (by omega) rfl,?_,by intro z j k;omega⟩
  have y:=g.strip (3*a+(i-2)) (by omega) (by omega) (by omega)
  rw [show 3*a+(i-2)+1=3*a+(i-1) by omega] at y
  exact fun x=>d (y.mp x)

#print axioms longLaw
end
end NearPass.SpineBand
