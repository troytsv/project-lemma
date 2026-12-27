import NearLineMiddlePassInnerB
namespace NearPass.Index
open Interval NearRim Hall Band Anchor Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q R : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500



theorem InnerC.keepTwo (s : Size a c) (u : InnerC a c l P) (p : P x) (q : P y) (d : x≠y)
    (n : (2*a+k a c<x ∧ x<3*a-1 ∧ 2*a+k a c<y ∧ y<3*a-1) ∨ 3*a≤x ∧ 3*a≤y)
    (g : pairs (duo a c P x y) (3*a+2) (3*a+(l-1))) :
    InnerC a c l (duo a c P x y) := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl;have :=u.lo;have :=u.hi;have :=u.odd
  refine ⟨duoFrame u.toFrame (by omega) (by omega),u.lo,u.odd,u.hi,
    fun _ b r=>(duoSame (by omega) (by omega) (by omega) (by omega)).mpr (u.row _ b r),
    fun _ b r=>(duoSame (by omega) (by omega) (by omega) (by omega)).trans (u.left _ b r),
    (duoSame (by omega) (by omega) (by omega) (by omega)).mpr u.zero,
    fun _ b r h=>u.gap _ b r h.1.1,?_,fun h=>u.empty h.1.1,g,fun _ h=>u.limit _ h.1.1⟩
  have :=u.tail
  rcases n with h|h
  · have e:=duoCount (a:=a) (l:=2*a+k a c) (r:=3*a-1) p q d (by omega) (by omega)
      (by omega) (by omega) (by omega) c;omega
  rw [popEq (Q:=P) (by intro z j v;exact duoSame (by omega) (by omega) (by omega) (by omega))];assumption

theorem InnerC.onC (s : Size a c) (u : InnerC a c l P) (p : P x) (q : P y) (d : x≠y)
    (j : 2*a+k a c<x) (r : x<3*a-1) (b : 2*a+k a c<y) (t : y<3*a-1) :
    InnerC a c l (duo a c P x y) := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl;have :=u.lo;have :=u.hi;have :=u.odd
  exact u.keepTwo s p q d (.inl ⟨j,r,b,t⟩) (u.strip.byEq (by omega)
    (fun _ _ _=>duoSame (by omega) (by omega) (by omega) (by omega)))

theorem InnerC.onD (s : Size a c) (u : InnerC a c l P) (p : P x) (q : P y) (d : x≠y)
    (j : 3*a≤x) (r : 3*a≤y)
    (e : x<3*a+2 ∨ 3*a+(l-1)≤x)
    (f : y<3*a+2 ∨ 3*a+(l-1)≤y) : InnerC a c l (duo a c P x y) := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl;have :=u.lo;have :=u.hi;have :=u.odd
  exact u.keepTwo s p q d (.inr ⟨j,r⟩) (u.strip.byEq (by omega)
    (fun _ _ _=>duoSame (by omega) (by omega) (by omega) (by omega)))

theorem InnerC.noHighC (s : Size a c) (u : InnerC a c l P)
    (p : P z) (j : 2*a≤z) (r : z<3*a) (w : ¬won a c (cut a c P z)) :
    2*a+k a c+l<z ∧ z<3*a-4 ∧ P (2*a+k a c+l) := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl;have :=u.lo;have :=u.hi;have :=u.odd
  have b : z<3*a-4 := Nat.lt_of_not_ge (fun h=>u.gap _ h r p)
  have e : 2*a+(c-3)≤z := by
    apply Classical.byContradiction;intro h
    obtain ⟨x,rfl⟩:=Nat.exists_eq_add_of_le j
    exact w (u.short s (centerReady s) (handles s) p (by omega))
  have d : ¬∀ i,P i → 3*a+k a c+l≤i → z+a≤i := by
    intro h;have g:=(u.pen s p e (by omega) h).1;exact w (done g.1 g.2)
  have top : 2*a+k a c+l<z := Nat.lt_of_not_ge (fun h=>d (by intros;omega))
  refine ⟨top,b,?_⟩
  apply Classical.byContradiction;intro t;apply d
  intro i q g;have :=u.limit _ q
  exact False.elim (t (u.field.2.2 i q _ (.inr (by omega)) (by unfold D;omega)))


end
end NearPass.Index
