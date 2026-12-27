import NearLineMiddleFringeBriefTip
import NearLineMiddleFringeBriefB
import NearLineMiddleFringeBriefLow
namespace NearPass.Index
open Interval NearRim Hall Band Anchor Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q R : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500


theorem BriefBoard.loss (s : Size a c) (h : BriefBoard a c P) : Loss a c off P := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl
  apply Anchor.solve (BriefBoard a c) _ h
  intro Q u
  refine ⟨fun z p=>by have :=u.bound _ p;omega,u.free s,?_⟩
  intro z d p
  by_cases e:3*a≤z
  · by_cases g:z=3*a+(c-5)
    · subst z;have b:=(u.swap s).2;exact .inl (done b.1 b.2)
    have n:z≠3*a:=fun f=>u.none (f ▸ p)
    have :=u.bound _ p
    obtain ⟨j,b,v,o,q,r,m⟩:=u.gap.mate p (by omega) (by omega) (by omega)
    refine Anchor.again q r (by omega) (by omega) (by omega) m
      ⟨duoFrame u.toFrame (by omega) (by omega),?_,?_,
      fun _ p=>u.bound _ p.1.1,fun p=>u.none p.1.1,
      u.gap.drop (by omega) (fun _ _ _=>duoBefore (by omega) (by omega)) o,
      (duoSame (by omega) (by omega) (by omega) (by omega)).mpr u.tip⟩
    · intro i g h;rw [duoSame (by omega) (by omega) (by omega) (by omega)];exact u.row i g h
    intro i g h;rw [duoSame (by omega) (by omega) (by omega) (by omega)];exact u.left i g h
  by_cases g:2*a≤z
  · exact .inl (u.pairC s g (by omega) p)
  obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le d
  apply Or.inl
  by_cases t:i<c-2
  · exact u.low s t p
  by_cases w:i=c-2
  · subst i;have b:=(u.swap s).1;exact done b.1 b.2
  have :=(u.row _ (by omega) (by omega)).mp p
  by_cases b:i<k a c
  · exact u.middle s (by omega) b
  by_cases v:i≤a-3
  · exact u.high s (by omega) v p
  by_cases y:i=a-2
  · exact u.pen s y
  rw [show a+i=2*a-1 by omega]
  have y:=(u.shell s (i:=0) (by omega) rfl).2
  exact done y.1 y.2

theorem brief (s : Size a c) : Brief a c := by
  intro P f b e g
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl
  refine BriefBoard.loss s ⟨f,b,e,?_,?_,?_,?_⟩
  · intro z h;by_cases d:3*a≤z
    · exact ((g _ d).mp h).2
    omega
  · rw [g _ (by omega)];omega
  · intro z d v t;rw [g _ (by omega),g _ (by omega)];omega
  rw [g _ (by omega)];omega

#print axioms brief

end
end NearPass.Index
