import NearLineMiddleFringeFlexFinish
namespace NearPass.Index
open Interval NearRim Hall Band Anchor Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q R : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500

open Anchor.Reserve Switch
namespace Flex

theorem arcLoss (s:Size a c) (f:Arcs a c P) : Loss a c off P:=by
  apply Anchor.solve (Arcs a c) _ f
  rintro Q ⟨r,u,f⟩
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl;have :=f.pos;have :=f.top
  have ll:=lowLaw s;have hl:=Table.highRule s
  refine ⟨fun z p=>by have:= f.roof z p;omega,f.free s,?_⟩
  intro z l p
  by_cases v : 3*a≤z
  · exact f.fourth s v p
  by_cases w : 2*a≤z
  · by_cases h:2*a+k a c≤z
    · exact f.high s h (by omega) p
    have u:=(f.row _ w (by omega)).mp p
    apply Or.inl
    by_cases e : r%2=0
    · by_cases b : z=2*a
      · subst z;exact f.cZero s ll hl e
      have :=f.count s;have :=f.small s
      exact nickPos s f.toFrame ((f.row _ (by omega) (by omega)).mpr (by omega))
        (f.full _ (by omega) (by omega)) (by omega) (by omega) (by omega) (by omega) p
    by_cases b : z=2*a
    · subst z;exact f.origin s (by omega)
    obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le w
    exact f.oddC s (by omega) (by omega) (by omega)
  by_cases g : z=a
  · subst z;exact .inl (f.atZero s ll)
  obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le l
  by_cases t : i<r ∧ i%2≠r%2
  · by_cases g : i=1
    · subst i; exact f.one s (Table.origin s) (by omega)
    exact f.opposite s (by omega) t.1 t.2
  apply Or.inl
  by_cases o : r%2=0
  · by_cases d:a+i=2*a-1
    · rw [d];exact f.evenLast s o
    exact f.evenB s o (by omega) (by omega) p (by omega)
  by_cases j : i<c-2
  · exact f.oddB s ll (by omega) (by omega) j p (by omega)
  exact f.oddUpper s (by omega) (by omega) (by omega) p

#print axioms arcLoss

end Flex
end
end NearPass.Index
