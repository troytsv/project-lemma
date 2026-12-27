import EightJetEndCorner
import EightJetEndProof
import EvenRayClose

namespace Interval.Eight.Jet
open End
noncomputable section
set_option maxRecDepth 12000
set_option maxHeartbeats 1900000

variable {a : Nat} {P : Board}

theorem startBoard (lo:31≤a) (o:a%2=1) (front:Front a 8 (initial a) (3*a-14) P) :
    Base a P false := by
  refine ⟨lo,o,⟨front.1,fun _ h _=>by omega,front.2.2⟩,?_,by simp⟩
  intro x h
  exact ⟨fun p=>⟨front.1 _ p,.inl rfl⟩,fun p=>front.2.1 _ h p.1⟩

theorem dark (lo:31≤a) (o:a%2=1) : ¬trigger a (initial a) :=
  (startBoard lo o (whole ..)).dark

theorem finalGate (lo:31≤a) (o:a%2=1) :
    Gate a 8 (trigger a) (3*a-14) allPts off (Front a 8 (initial a) (3*a-14)) where
  step _ h _ _ _ := Front.cutAt h (by omega)
  test P h := by
    have b:=startBoard lo o h
    refine ⟨?_,fun t=>False.elim t⟩
    rintro (w|⟨j,n,v⟩)
    · exact b.dark w
    have lt:j<3*a-14:=by
      by_cases u:3*a-14≤j
      · exact False.elim (n ⟨j-(3*a-14),True.intro,by omega⟩)
      omega
    exact b.clear verified _ lt v

theorem noOpen (lo:31≤a) (o:a%2=1) (x:Nat) :
    ¬goodAt a 8 (trigger a) (initial a) x := by
  rw [(finalGate lo o).full (whole ..) (fun t=>t) (fun i _=>by unfold initial hole;omega)]
  rintro ⟨i,_,v⟩
  exact Interval.tail (by omega) (Layers.Ray.evenTail (by decide) (by omega) o (by decide)) i v

#print axioms dark
#print axioms finalGate
#print axioms noOpen

end
end Interval.Eight.Jet
