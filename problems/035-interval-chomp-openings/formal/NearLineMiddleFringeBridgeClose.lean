import NearLineMiddleFringeBridgeLock
namespace NearPass.Index
open Interval NearRim Hall Band Anchor Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q R : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500


namespace Bridge
open Hinge

theorem BridgePair.loss (s : Size a c) (sw : GuardedLaw a c)
    (u : BridgePair a c l w t P Q) (bl : l<c-3) : Loss a c off Q := by
  have ll:=lowLaw s
  have hl:=Table.highRule s
  have hh:=(common s).hall
  have ext : ExtendedELaw a c :=extendedE s ll hl hh
  apply Anchor.solve (Side a c l w) _ ⟨t,P,u⟩
  rintro Q ⟨b,P,d⟩
  have :=s.width;have :=s.offset;have :=s.odd;have :=s.even
  have :=d.ref.near;have :=d.ref.below;have :=d.ref.lo;have :=d.ref.rem;have :=d.ref.pair
  have ke : k a c=a+1-c :=rfl
  have z (i) (p : Q i) : i<2*a+k a c ∨ 3*a≤i ∧ i<3*a+k a c := by
    by_cases h : 3*a≤i
    · have :=d.fourth h p;omega
    exact d.ref.zone s _ ((d.eq _ (by omega) (by omega)).mp p)
  obtain ⟨p0,_,prev,n⟩ := d.ref.ready s (by omega)
  have free := LowC.lowQuiet s ll hl d.board
    ((d.atB (by omega)).mpr (d.ref.low 0 (by omega))) (fun _=>(d.atB (by omega)).mpr prev)
    (by rw [d.uEq s];exact n)
  refine ⟨fun i p=>by have :=z _ p;omega,free,?_⟩
  intro x h p
  by_cases j:3*a≤x
  · by_cases y:x=3*a+w+1
    · subst x
      have e:=(d.tip s sw (i:=c-2) (by omega) (by omega) (by omega)).2
      exact .inl (done e.1 e.2)
    exact d.right s p j y
  by_cases k':2*a≤x
  · exact .inl (LowC.nearPair s hh d.board z d.eb (by rw [d.cEq (by omega)];exact d.ref.ct s)
      k' (by omega) p ((d.eq _ (by omega) (by omega)).mpr p0))
  obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le h
  have q:=(d.atB (by omega)).mp p
  by_cases e:i<c-2
  · by_cases t:i=0 ∨ (i≤l ∧ i%2=1) ∨ (l<i ∧ i%2=0)
    · exact .inl (d.hit s p e t)
    by_cases r:w<i
    · exact .inl (d.lock s ll hl hh p r e)
    left
    rw [d.gone (by unfold D;omega) (by unfold D;omega)]
    exact d.ref.toE (b:=i) s ext q (d.ref.low (i+1) (by omega)) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by intros;omega) (by omega)
  by_cases t:i<b ∧ i%2=0
  · have e:=(d.tip s sw (by omega) t.1 t.2).1
    exact .inl (done e.1 e.2)
  by_cases r:i<c-1+w
  · exact d.mid s q (by omega) r (by omega)
  have ne:i≠c-1+w:=fun m=>d.ref.hole (m ▸ q)
  by_cases y:i≤a-3
  · exact .inl (d.high s bl (by omega) y)
  left
  rw [d.gone (by unfold D;omega) (by unfold D;omega)]
  by_cases k:i=a-2
  · exact d.ref.lock s ll hl hh (b:=c-3) q (.inr (by omega))
  rw [show a+i=2*a-1 by omega];exact d.ref.last s ll hl hh

#print axioms BridgePair.loss

end Bridge

end
end NearPass.Index
