import NearLineFansBand
import NearLineMiddlePassZ
import NearLineMiddlePassLastWin
namespace NearPass.Fans
open Interval NearRim
noncomputable section
variable {a c n m t x y i j l r z b h p k' u v w : Nat} {P Q : Board}
set_option maxHeartbeats 1500000
set_option maxRecDepth 4200

open Band
namespace Line

theorem firstX (h : Line a c 31 P) (s : Size a c) (m : MiddleLaw a c) :
    ¬goodAt a c off P (3*a-1) := by
  have :=s.width;have :=s.offset
  have f:=initialZone (P:=first a c) s (whole ..)
  have d:=f.xPair s m (.inr (by omega)) (.inr (by omega))
  have eq : duo a c (first a c) (3*a-1) (a+(c-2))=duo a c P (3*a-1) (a+(c-2)) := by
    funext z;apply propext
    rw [duoEq,duoEq]
    refine ⟨fun p=>⟨?_,p.2⟩,fun p=>⟨h.field.1 _ p.1,p.2⟩⟩
    have w:=p.2;unfold D at w
    by_cases l:z<a
    · exact h.base _ l p.1
    by_cases u:z<2*a
    · exact h.row _ (by omega) u
    by_cases v:z<3*a
    · exact h.before s (by omega) (by omega)
    by_cases t:z=3*a
    · exact t.symm ▸ (h.last s).2.2.2.mpr (.inl rfl)
    exact h.fourth _ (by omega) (by omega) (by omega) (by omega)
  refine stop (y:=a+(c-2)) ⟨⟨h.row _ (by omega) (by omega),by unfold D;omega⟩,?_⟩
  change Loss a c off (duo a c P _ _)
  rw [←eq]
  exact d.2.2

theorem shallow (h : Line a c n P) (s : Size a c) (cLaw : LowCLaw a c)
    (u : t<c-2) (o : t≠1 ∨ P (3*a)) :
    ¬goodAt a c off P (2*a+t) := by
  have :=s.width;have :=s.offset
  let y:=a+(c-1)+2*(t/2)
  have f:=initialZone (P:=first a c) s (whole ..)
  have b:=cLaw f u (.inr (.inr (by omega)))
  have eq : duo a c (first a c) (2*a+t) y=duo a c P (2*a+t) y := by
    funext z;apply propext
    rw [duoEq,duoEq]
    refine ⟨fun p=>⟨?_,p.2⟩,fun p=>⟨h.field.1 _ p.1,p.2⟩⟩
    have w:=p.2;unfold D y at w
    by_cases l:z<a
    · exact h.base _ l p.1
    by_cases v:z<2*a
    · exact h.row _ (by omega) v
    by_cases k:z<3*a
    · exact h.before s (by omega) (by omega)
    by_cases r:z=3*a
    · exact r.symm ▸ o.resolve_left (by omega)
    exact h.fourth _ (by omega) (by omega) (by omega) (by omega)
  refine stop (y:=y) ⟨⟨h.row _ (by unfold y;omega) (by unfold y;omega),b.1.2⟩,?_⟩
  change Loss a c off (duo a c P _ _)
  rw [←eq]
  exact b.2

theorem finalB (h : Line a c n P) (s : Size a c) (g : Common a c) :
    ¬goodAt a c off P (2*a-1) := by
  have :=s.width;have :=s.offset;have :=s.odd
  by_cases y:P (3*a-2)
  · exact stop (lastB s g.high g.hall h.toFrame (h.bc s) y)
  have no : ¬P (3*a-3) := fun z=>y ((h.last s).2.1.mpr (by have := (h.last s).1.mp z;omega))
  let Q:=duo a c P (2*a-1) (2*a)
  have b : ∀ z,2*a≤z → z<3*a → (Q z ↔ 2*a<z ∧ z<3*a-3 ∧ z≠2*a+(2*c-3)) := by
    intro z l u
    by_cases d:z<3*a-3
    · unfold Q;rw [duoBefore (by omega) (by omega),h.third _ l d];omega
    apply iff_of_false _ (by omega)
    intro p
    have t:=p.1.2;unfold D at t
    rcases (show z=3*a-3 ∨ z=3*a-2 by omega) with rfl|rfl
    · exact no p.1.1
    exact y p.1.1
  refine stop (y:=2*a) ⟨⟨h.before s (by omega) (by omega),by unfold D;omega⟩,?_⟩
  have kk:k a c=a+1-c:=rfl
  apply g.hall.hall (P:=Q) (m:=c-2) (duoFrame h.toFrame (by omega) (by omega)) (by omega)
  · intro z p
    have :=h.top z p.1.1
    have d:=p.1.2; have e:=p.2;unfold D at d e
    by_cases v:2*a≤z ∧ z<3*a
    · have :=(b z v.1 v.2).mp p;omega
    omega
  · exact fun i u=>⟨⟨h.row _ (by omega) (by omega),by unfold D;omega⟩,by unfold D;omega⟩
  · exact fun p=>p.2 (.inl rfl)
  · have := cutCount (P:=Q) (l:=a) (r:=2*a) (x:=2*a-1) (by omega) (by omega)
      (by intro z l u;unfold Q;rw [duoBefore (by omega) (by omega),and_iff_right (h.row _ l u)];omega)
    unfold NearPass.above;omega
  · have :=cutCount (P:=Q) (l:=2*a+1) (r:=3*a-3) (x:=2*a+(2*c-3)) (by omega) (by omega)
      (fun z l u=>(b z (by omega) (by omega)).trans (by omega))
    unfold T
    rw [Gap.add _ (j:=2*a+1) (by omega) (by omega),Gap.add _ (l:=2*a+1) (j:=3*a-3)
      (by omega) (by omega),pop0 (l:=2*a) (by intro z l u p;have :=(b z l (by omega)).mp p;omega),
      pop0 (l:=3*a-3) (by intro z l u p;have :=(b z (by omega) (by omega)).mp p;omega)]
    omega
  refine ⟨fun i=>i-1,?_⟩
  intro i l u _ e
  dsimp only
  exact ⟨by omega,by omega,(b (2*a+(i-1)) (by omega) (by omega)).mpr (by omega),by intros;omega⟩

end Line

end
end NearPass.Fans
