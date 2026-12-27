import NearLineMiddleCanopyOneAbove
import NearLineMiddleRidgeOneShort
import NearLineMiddleRidgeOneLast
namespace NearPass.Index
open Interval NearRim Hall Band Anchor Two Single
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q R : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500


theorem Canopy.endTail (s : Size a c) (u : Canopy a c P) :
    pop P (2*a+k a c) (3*a-2)%2=0 := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl
  have h:=u.tail;unfold Anchor.far at h
  rw [NearRim.popAdd P (j:=3*a-2) (by omega) (by omega),pop0 u.upper] at h
  omega

theorem Canopy.moveB (s : Size a c) (sw : Hinge.GuardedLaw a c)
    (u : Canopy a c P) (b : a≤x) (r : x<2*a) : ¬ goodAt a c off P x := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl
  have last:=u.upper (3*a-1) (by omega) (by omega)
  by_cases e : x=2*a-1
  · subst x;exact u.toCover.last s
  by_cases e : x=2*a-2
  · subst x
    have q:=(u.toCover.pen s last (u.endTail s) u.guard (z:=2*a+(c-3))
      ((u.left _ (by omega) (by omega)).mpr (by omega)) (by omega) (by omega)).2
    exact fun g=>done q.1 q.2 g.2
  by_cases h : a+(c-2)≤x
  · exact u.toCover.highB s h (by omega)
  obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le b
  by_cases z:i=0 ∨ i=1 ∨ i%2=0
  · exact u.toCover.small s (by omega) z
  exact u.toCover.lowB s sw last (by omega) (by omega) (by omega)

theorem can (s : Size a c) (sw : Hinge.GuardedLaw a c)
    (gl : Anchor.Gap.CenterLaw a c) (gh : Handles a c)
    {P : Board} (u : Canopy a c P) : Loss a c off P := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl
  apply Anchor.solve (Canopy a c) _ u
  intro Q f
  refine ⟨?_,f.toCover.free s,?_⟩
  · intro i h;by_cases v:3*a≤i
    · have :=f.high _ h v;omega
    omega
  intro z b p
  by_cases y:z<2*a
  · exact .inl (fun w=>f.moveB s sw b y ⟨p,w⟩)
  by_cases t:3*a≤z
  · exact f.upperPair s t p
  have r : z<3*a-2:= Nat.lt_of_not_ge (fun h=>f.upper _ h (by omega) p)
  by_cases h:z<2*a+(c-3)
  · obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (show 2*a≤z by omega)
    exact .inl (fun w=>f.toCover.short s gl gh (by omega) p ⟨p,w⟩)
  have roof:=f.upper (3*a-1) (by omega) (by omega)
  by_cases h':z≤2*a+k a c+1
  · have w:=(f.toCover.pen s roof (f.endTail s) f.guard p (by omega) h').1
    exact .inl (done w.1 w.2)
  by_cases j:Q (2*a+k a c+1)
  · exact f.interior s (by omega) r p j
  have cap : ∀ i, Q i → 3*a-1≤i → z+a≤i ∧ i<4*a-3 :=by
    intro i q d
    have t : i≠3*a-1 := fun e=>roof (e ▸ q)
    have :=f.high _ q (by omega)
    exact False.elim (j (f.field.2.2 i q _ (.inr (by omega)) (by unfold D;omega)))
  have w:=(f.toCover.penRaw s (f.endTail s) p (by omega) r cap (fun x _=>False.elim (j x))).1
  exact .inl (done w.1 w.2)

#print axioms can

end
end NearPass.Index
