import NearLineMiddleFringeBridgeClose
namespace NearPass.Index
open Interval NearRim Hall Band Anchor Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q R : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500


namespace Bridge
open Hinge

theorem BridgePair.endpoint (s : Size a c) (u : BridgePair a c l w t P Q)
    (bl : l=c-3) (b : c-1+w<i) (r : i≤a-3) :
    won a c (cut a c Q (a+i)) := by
  subst l
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl;have :=u.ref.near;have :=u.ref.below;have :=u.ref.lt;have :=u.ref.span;have :=u.ref.lo
  have ll:=lowLaw s
  have hl:=Table.highRule s
  by_cases d:k a c≤i
  · rw [u.gone (by unfold D;omega) (by unfold D;omega)]
    have y:=u.ref.higher (v:=t-1) (x:=2*a+(t-1)) s d (u.ref.post _ b (by omega)) (.inr (by omega))
    exact done y.2.1 (LowC.wideGood s ll hl (common s).hall (Table.prot s) y.2.2)

  have y : duo a c Q (a+i) (2*a-1) = duo a c P (a+i) (2*a-1) := by
    rw [swapped,swapped (P:=P)];unfold duo;rw [u.gone (by unfold D;omega) (by unfold D;omega)]
  apply done (survives ((u.atB (by omega)).mpr (u.ref.full (2*a-1) (by omega) (by omega)))
    (by omega) (by omega))
  change Loss a c off (duo a c Q (a+i) (2*a-1))
  rw [y]
  refine Last.good s ll hl ⟨u.ref.dusk s b (by omega) (.inr rfl),fun p=>p.2 (.inl rfl),?_⟩
  intro z h v p
  exact iff_of_true ((duoSame (by omega) (by omega) (by omega) (by omega)).mpr
    (u.ref.full _ h (by omega))) ((duoSame (by omega) (by omega) (by omega) (by omega)).mpr
    (u.ref.full _ (by omega) (by omega)))

theorem BridgePair.complete (s : Size a c) (sw : GuardedLaw a c)
    (u : BridgePair a c l w t P Q) : Loss a c off Q := by
  have ll:=lowLaw s
  have hl:=Table.highRule s
  have hh:=(common s).hall
  have ext : ExtendedELaw a c :=extendedE s ll hl hh
  apply Anchor.solve (Side a c l w) _ ⟨t,P,u⟩
  rintro Q ⟨b,P,d⟩
  have :=s.width;have :=s.offset;have :=s.odd;have :=s.even
  have :=d.ref.lt;have :=d.ref.near;have :=d.ref.below;have :=d.ref.lo;have :=d.ref.rem;have :=d.ref.pair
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
  · by_cases b : l<c-3
    · exact .inl (d.high s b (by omega) y)
    exact .inl (d.endpoint s (by have := d.ref.lt;omega) (by omega) y)
  left
  rw [d.gone (by unfold D;omega) (by unfold D;omega)]
  by_cases k:i=a-2
  · exact d.ref.lock s ll hl hh (b:=c-3) q (.inr (by omega))
  rw [show a+i=2*a-1 by omega];exact d.ref.last s ll hl hh

#print axioms BridgePair.complete

end Bridge

end
end NearPass.Index
