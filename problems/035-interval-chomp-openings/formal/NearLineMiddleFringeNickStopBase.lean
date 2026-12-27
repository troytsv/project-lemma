import NearLineMiddleFringeNickLow
namespace NearPass.Index
open Interval NearRim Hall Band Anchor Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q R : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500


theorem singleZero (s : Size a c) (f : Frame a c P)
    (row : ∀ z,2*a≤z → (P z ↔ z=2*a))
    (b0 : P a) (b3 : P (a+3)) (gap1 : ¬P (a+1)) (gap2 : ¬P (a+2))
    (last : P (2*a-1) ∨ P (2*a-2)) (prev : P (2*a-2) ∨ P (2*a-3))
    (n : U a P (c-2)%2=0) (blank : ¬P (a+(c-3))) (o : above a P%2=1) :
    Loss a c off P := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl
  have low : U a P (c-3)=U a P (c-2) :=by
    unfold U
    rw [NearRim.popAdd _ (l:=a) (j:=a+(c-3)) (r:=a+(c-2)) (by omega) (by omega),
      pop0 (l:=a+(c-3)) (by intro z b d p;exact blank ((show z=a+(c-3) by omega) ▸ p)),Nat.add_zero]
  have free : AFree a c P := by
    apply LowC.aQuiet s (lowLaw s) (Table.highRule s) f b0
    intro i v e g
    by_cases h : c-3≤i
    · left
      rcases show i=c-3 ∨ i=c-2 by omega with rfl|rfl <;> omega
    rcases prev with pr|pr <;>
      have :=LowC.oneAt pr (l:=a+k a c+i) (r:=2*a)
        (by omega) (by omega) (by omega) (by omega) e g <;> omega
  apply Anchor.solve (fun Q=>Q=P) _ rfl
  intro Q eq;subst Q
  refine ⟨fun z p=>by by_cases h:2*a≤z;have :=(row z h).mp p;omega;omega,free,?_⟩
  intro z b p
  apply Or.inl
  by_cases g:2*a≤z
  · obtain rfl: z=2*a:=(row _ g).mp p
    apply Hall.oddPure s (lowLaw s) (Table.highRule s) (f.keep (by omega))
    · unfold above at *;rw [cPop (by omega) (by omega)];omega
    intro z q;by_cases d:2*a≤z
    · have :=(row _ d).mp q.1;have :=q.2;unfold D at this;omega
    omega
  by_cases m:z=a
  · subst z
    obtain ⟨i,v,t,e,j⟩ : ∃ i,3<i ∧ i<c-1 ∧ H a c P i=1 ∧ U a P i%2=0 :=by
      by_cases q:P (2*a-1)
      · exact ⟨c-2,by omega,by omega,Guarded.lastH s q,n⟩
      refine ⟨c-3,by omega,by omega,?_,by omega⟩
      unfold H;rw [NearRim.popAdd _ (j:=2*a-1) (by omega) (by omega),
        popfull (by intro z b v;rw [show z=2*a-2 by omega];exact last.resolve_left q),
        pop0 (l:=2*a-1) (by intro z b v p;exact q ((show z=2*a-1 by omega) ▸ p))];omega
    have d : U a (cut a c P a) i+1=U a P i:=dPop (by omega) (by omega) (by omega) b0
    have g : H a c (cut a c P a) i=H a c P i:=cPop (by omega) (by omega)
    intro loss
    apply (recursion.mp loss).2
    refine ⟨i,(lowLaw s _ (f.keep (by omega)) _ t).mpr ⟨by omega,by omega,.inl ⟨?_,3,v,
      ⟨survives b3 (by omega) (by omega),?_⟩,rfl⟩⟩⟩
    · unfold T;rw [pop0 (by intro z l v p;have :=p.2;unfold D at this;omega)]
    intro j v p
    rcases show j=0 ∨ j=1 ∨ j=2 by omega with rfl|rfl|rfl
    · exact p.2 (.inl rfl)
    · exact gap1 p.1
    exact gap2 p.1
  have r : above a (cut a c P z)+1=above a P:=dPop (by omega) (by omega) (by omega) p
  have a0:=survives (a:=a) (c:=c) (x:=z) ((row (2*a) (by omega)).mpr rfl) (by omega) (by omega)
  have k0:above a (duo a c P z (2*a))=above a (cut a c P z):=cPop (by omega) (by omega)
  refine done a0 ((common s).hall.near (P:=duo a c P z (2*a))
    (duoFrame f b (by omega)) ?_ ((duoSame (by omega) (by omega) (by omega) (by omega)).mpr b0)
    (fun q=>q.2 (.inl rfl)) (by omega) ?_)
  · intro w q;by_cases v:2*a≤w
    · have :=(row _ v).mp q.1.1;omega
    omega
  unfold T;rw [pop0 (by intro w l v q;exact q.2 (.inl ((row _ l).mp q.1.1).symm))]

end
end NearPass.Index
