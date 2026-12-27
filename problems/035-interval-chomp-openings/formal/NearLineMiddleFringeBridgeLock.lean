import NearLineMiddleFringeBridgePair
namespace NearPass.Index
open Interval NearRim Hall Band Anchor Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q R : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500


namespace Bridge
open Hinge

theorem BridgePair.fourth (u : BridgePair a c l w t P Q) (j : 3*a≤z) (p : Q z) :
    3*a+w+1≤z ∧ z<3*a+(l-1) := by
  have :=u.ref.below;have :=u.ref.rem;have :=u.ref.pair
  have h : z≠3*a+w:=fun d=>u.lo (d ▸ p)
  by_cases t : z=3*a+w+1
  · omega
  have :=u.ref.fourth _ j ((u.eq _ h t).mp p);omega

theorem BridgePair.lock (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (hh : HallLaw a c) (u : BridgePair a c l w t P Q)
    (p : Q (a+i)) (lo : w<i) (hi : i<c-2) : won a c (cut a c Q (a+i)) :=by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl;have :=u.ref.near;have :=u.ref.below;have :=u.ref.lt;have :=u.ref.span;have :=u.ref.lo
  let R := duo a c Q (a+i) (a+2)
  have q := (u.atB (by omega)).mpr (u.ref.low 2 (by omega))
  have n : above a R+2=above a Q := duoCount p q (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) c
  have := u.eb
  have low (z : Nat) (h : a≤z) (v : z<a+(c-2)) : R z ↔ z≠a+i ∧ z≠a+2 := by
    unfold R;rw [duoBefore (by omega) (by omega),and_iff_right (by
      rw [←Nat.add_sub_of_le h];exact (u.atB (by omega)).mpr (u.ref.low _ (by omega)))]
  have hi' (z : Nat) (h : a+k a c≤z) (v : z<2*a) : R z ↔ z≠a+i := by
    unfold R;rw [duoBefore (by omega) (by omega),and_iff_right ((u.atB v).mpr (u.ref.full _ h v))];omega
  refine done (survives q (by omega) (by omega)) (Anchor.anchor (x:=2) (r:=2) (t:=c-2) (P:=R)
    s ll hl hh ⟨⟨duoFrame u.board (by omega) (by omega),by omega,by omega,by omega,
    by omega,by omega,by omega,fun h=>((low _ (by omega) (by omega)).mp h).2 rfl,?_,?_⟩,
    by omega,by omega,by omega,(hi' _ (by omega) (by omega)).mpr (by omega),?_,?_,?_⟩)
  · intro z h v e;rw [low _ (by omega) (by omega),low _ (by omega) (by omega)];omega
  · intro z v;unfold R;rw [duoEq]
    by_cases r : z<3*a
    · rw [u.atC v r];unfold D;omega
    exact iff_of_false (fun j=>by have :=u.fourth (by omega) j.1;unfold D at j;omega) (by omega)
  · unfold U
    have j := popDrop (P:=fun z=>z≠a+i) (Q:=R) (l:=a) (r:=a+(c-2)) (x:=a+2)
      (by omega) (by omega) (by omega) (fun _ h v=>low _ h v)
    have h : pop (fun z=>z≠a+i) a (a+(c-2))+1=a+(c-2)-a :=
      cutCount (x:=a+i) (by omega) (by omega) (fun _ _ _=>Iff.rfl)
    omega
  · unfold H;rw [popfull (by intro z h v;exact (hi' _ (by omega) v).mpr (by omega))];omega
  unfold H;rw [popfull (by intro z h v;exact (hi' _ (by omega) v).mpr (by omega))];omega

end Bridge

namespace Bridge
open Hinge

theorem BridgePair.uEq (s : Size a c) (u : BridgePair a c l w t P Q) :
    U a Q (c-2)=U a P (c-2) := by
  have :=s.width
  exact popEq (fun _ _ _=>u.atB (by omega))

theorem BridgePair.cEq (u : BridgePair a c l w t P Q) (d:i≤a) :
    T a Q i = T a P i :=
  popEq (fun _ _ _=>u.eq _ (by omega) (by omega))

theorem BridgePair.hit (s : Size a c) (u : BridgePair a c l w t P Q)
    (p : Q (a+i)) (r : i<c-2)
    (d : i=0 ∨ (i≤l ∧ i%2=1) ∨ (l<i ∧ i%2=0)) :
    won a c (cut a c Q (a+i)) := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl;have :=u.ref.near;have :=u.ref.below;have :=u.ref.lt;have :=u.ref.span;have :=u.ref.lo
  obtain ⟨v,b,_,e⟩ := u.ref.ready s (by omega)
  have y:=(u.atB (by omega)).mpr b
  apply LowC.hitLow s (lowLaw s) u.board (by rw [u.uEq s];exact e) (by omega)
    (Guarded.lastH s y) y r p ((u.atB (by omega)).mpr (u.ref.low _ (by omega)))
    ((u.eq _ (by omega) (by omega)).mpr v)
  rw [u.cEq (by omega)];have h := u.ref.parity s r; split at h <;> omega

theorem BridgePair.high (s : Size a c) (u : BridgePair a c l w t P Q)
    (bl : l<c-3) (b : c-1+w<i) (r : i≤a-3) :
    won a c (cut a c Q (a+i)) := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl;have :=u.ref.near;have :=u.ref.below;have :=u.ref.lt;have :=u.ref.span;have :=u.ref.lo
  have ll:=lowLaw s
  have hl:=Table.highRule s
  by_cases d:k a c≤i
  · rw [u.gone (by unfold D;omega) (by unfold D;omega)]
    have y:=u.ref.higher (v:=t-1) (x:=2*a+(t-1)) s d (u.ref.post _ b (by omega)) (.inr (by omega))
    exact done y.2.1 (LowC.wideGood s ll hl (common s).hall (Table.prot s) y.2.2)
  have y : duo a c Q (a+i) (2*a-2) = duo a c P (a+i) (2*a-2) := by
    rw [swapped,swapped (P:=P)];unfold duo;rw [u.gone (by unfold D;omega) (by unfold D;omega)]
  apply done (survives ((u.atB (by omega)).mpr (u.ref.full (2*a-2) (by omega) (by omega)))
    (by omega) (by omega))
  change Loss a c off (duo a c Q (a+i) (2*a-2))
  rw [y]
  refine Prev.good s ll hl ⟨u.ref.dusk s b (by omega) (.inl rfl),by omega,?_⟩
  intro z h q;change duo a c P (a+i) (2*a-2) z ↔ _
  rw [duoBefore (by omega) (by omega),and_iff_right (u.ref.full _ h q)];omega

end Bridge

end
end NearPass.Index
