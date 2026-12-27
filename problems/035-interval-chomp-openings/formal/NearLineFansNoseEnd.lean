import NearLineFansNoseMid
import NearLineMiddleRidgeOneFront
import NearLineMiddleCanopyOneEven
import NearLineMiddleProtectedHingePlain
namespace NearPass.Fans
open Interval NearRim
noncomputable section
variable {a c n m t x y i j l r z b h p k' u v w : Nat} {P Q : Board}
set_option maxHeartbeats 1500000
set_option maxRecDepth 4200

open Band Hall Anchor Hinge Index

theorem Nose.short (s : Size a c) (front : Anchor.Gap.FrontLaw a c) (u : Nose a c P)
    (j : 2*a≤x) (v : x<2*a+(c-3)) (p : P x) : won a c (cut a c P x) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le j
  let Q:=duo a c P (2*a+i) (a+(c-2))
  have ne :=(u.left s _ (by omega) (by omega)).mp p
  have b:=u.row (a+(c-2)) (by omega) (by omega)
  have eq (z) (h : 2*a≤z) : Q z ↔ z<2*a+(c-2) ∧ z≠2*a+1 ∧ z≠2*a+i := by
    unfold Q;rw [duoEq]
    by_cases e : z<2*a+(c-2)
    · rw [u.left s _ h e];unfold D;omega
    exact iff_of_false (fun p=>by have :=u.roof _ p.1 s;unfold D at *;omega) (by omega)
  have eb (z) (h : a≤z) (v : z<2*a) : Q z ↔ z≠a+(c-2) := by
    unfold Q;rw [duoBefore (by omega) (by omega),and_iff_right (u.row _ h v)];omega
  have frm : Frame a c Q:=duoFrame u.toFrame (by omega) (by omega)
  apply done (survives b (by omega) (by omega))
  by_cases h : i=0
  · apply (common s).hall.near (P:=Q) frm _ ((eb _ (by omega) (by omega)).mpr (by omega))
      (fun p=>by have :=(eq _ (by omega)).mp p;omega)
    · have :=cutCount (by omega) (by omega) eb;unfold above;omega
    · unfold T;rw [Gap.add _ (j:=2*a+2) (by omega) (by omega),
        Gap.add _ (l:=2*a+2) (j:=2*a+(c-2)) (by omega) (by omega),
        pop0 (r:=2*a+2) (by intro z l t p;have :=(eq _ l).mp p;omega),
        pop0 (l:=2*a+(c-2)) (by intro z l t p;have :=(eq _ (by omega)).mp p;omega),
        popfull (fun _ l t=>(eq _ (by omega)).mpr (by omega))];omega
    intro z p;by_cases e : z<2*a
    · omega
    have :=(eq _ (by omega)).mp p;omega
  refine front (P:=Q) frm (x:=i) (by omega) (by omega) (by intro t h;rw [eb _ (by omega) (by omega)];omega) eq ?_
  intro d
  apply handleFront s
  intro j h;rw [eq _ (by omega)];omega


theorem Nose.toHead (s : Size a c) (u : Nose a c P) : Single.Head a c P :=
  ⟨u.toFrame,u.row,u.left s,fun _ p l=>False.elim (by have :=u.roof _ p s;omega)⟩

def FlatReturn (a c : Nat) := ∀ {Q : Board}, Single.Head a c Q →
  pop Q (2*a+(c-2)) (3*a-2)%2=0 → ¬Q (3*a-4) → (∀ z,Q z → z<3*a-2) → Loss a c off Q

/-- Remove H = C_(a-4), answering H itself by its predecessor.  Two moves preserve
evenness and put every remaining C position under the flat-board theorem. -/
theorem Nose.tail (s : Size a c) (flat : FlatReturn a c)
    (u : Nose a c P) (l : 2*a+(c-2)≤x) (p : P x) : ¬goodAt a c off P x := by
  have :=s.width;have :=s.offset;have :=s.even
  have v:=u.roof _ p s
  let y:=if x=3*a-4 then 3*a-5 else 3*a-4
  have d : (x=3*a-4 ∧ y=3*a-5) ∨ (x≠3*a-4 ∧ y=3*a-4) := by unfold y;split <;> omega
  have q : P y := (u.face _ (by omega)).mpr (by omega)
  let Q:=duo a c P x y
  have e (z) (j : a≤z) (t : z<2*a+(c-2)) : Q z ↔ P z :=duoSame (by omega) (by omega) (by omega) (by omega)
  have :=duoCount (a:=a) p q (by omega) l v (by omega) (by omega) (by omega) c
  have :=u.even s
  refine stop (y:=y) ⟨survives q (by omega) (by omega),flat (Q:=Q)
    ⟨duoFrame u.toFrame (by omega) (by omega),
      fun _ h b=>(e _ h (by omega)).mpr (u.row _ h b),
      fun _ h b=>(e _ (by omega) b).trans (u.left s _ h b),
      fun _ p h=>(u.toHead s).high _ p.1.1 h⟩
      (by unfold Q;omega) ?_ (fun _ p=>u.roof _ p.1.1 s)⟩
  intro h
  have r:=h.1.2;have w:=h.2;unfold D at r w;omega

theorem noseLaw (s : Size a c) (sw : Hinge.GuardedLaw a c) (front : Anchor.Gap.FrontLaw a c)
    (pr : Anchor.Pen.Law a c) (flat : FlatReturn a c) : NoseLaw a c := by
  intro P u
  have :=s.width;have :=s.offset;have :=s.even
  refine recursion.mpr ⟨id,?_⟩
  rintro ⟨z,p,d⟩
  by_cases ax : z<a
  · exact stop (repliesA s u.field u.base (fun z h=>u.row _ (by omega) (by omega)) p ax) ⟨p,d⟩
  by_cases t : 2*a+(c-2)≤z
  · exact u.tail s flat t p ⟨p,d⟩
  by_cases h : z=2*a+(c-3)
  · subst z;exact stop (u.pairPen s pr).1 ⟨p,d⟩
  by_cases e : 2*a≤z
  · exact u.short s front e (by omega) p d
  by_cases pb : z=2*a-2
  · subst z;exact stop (u.pairPen s pr).2 ⟨p,d⟩
  by_cases lb : z=2*a-1
  · subst z;exact u.lastB s (Table.double s) ⟨p,d⟩
  by_cases b : a+(c-2)≤z
  · exact u.highB s (plainLaw s (lowLaw s) (Table.highRule s)) b (by omega) ⟨p,d⟩
  obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (Nat.le_of_not_lt ax)
  by_cases f : 3≤i ∧ i%2=1
  · have n : ¬P (3*a-1):=fun q=>by have :=u.roof _ q s;omega
    exact (u.toHead s).lowB s sw f.1 (by omega) f.2 (fun _=>n) (.inl n) ⟨p,d⟩
  exact u.small s (by omega) (by omega) ⟨p,d⟩

#print axioms noseLaw

end
end NearPass.Fans
