import NearLineMiddleCanopyOneSlideClose
namespace NearPass.Index
open Interval NearRim Hall Band Anchor Two Single
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q R : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500


theorem Cover.penRaw (s : Size a c) (u : Cover a c P)
    (tail : pop P (2*a+k a c) (3*a-2)%2=0)
    (p : P z) (b : 2*a+(c-3)≤z) (r : z<3*a-2)
    (hi : ∀ i, P i → 3*a-1≤i → z+a≤i ∧ i<4*a-3)
    (g : P (2*a+k a c+1) → P (3*a-4) → P (3*a-5) ∧ 3*a-5≠z) :
    pair a c P z (2*a-2) := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl
  let Q := duo a c P z (2*a-2)
  apply both p (u.row _ (by omega) (by omega)) (by omega) (by omega) (by omega)
  have same (i) (d : 2*a≤i) (v : i<3*a-2) : Q i ↔ P i ∧ i≠z := by
    unfold Q;rw [duoBefore (by omega) (by omega)]
    exact and_congr_right (fun _=>by omega)
  have sd : Pen.Seed a c 1 Q := by
    refine ⟨duoFrame u.toFrame (by omega) (by omega),by omega,by omega,by omega,?_,?_⟩
    · intro i v
      unfold Q;rw [duoBefore (by omega) (by omega)]
      exact and_iff_right (u.row _ (by omega) (by omega)) |>.trans (and_iff_right (by omega))
    intro i v;rw [same _ (by omega) (by omega),u.left _ (by omega) (by omega)];omega
  have cap (i) (q : Q i) : i<3*a-2 := by
    have e:=q.1.2;have d:=q.2;unfold D at e d
    by_cases t:3*a-1≤i
    · have := hi _ q.1.1 t;omega
    omega
  have top : Q (2*a+k a c+1) → Q (3*a-4) → Q (3*a-5) := fun x y =>
    (same _ (by omega) (by omega)).mpr (g x.1.1 y.1.1)
  have even : pop Q (2*a+(c-3)) (3*a-2)%2=0 := by
    have n : pop Q (2*a+(c-3)) (3*a-2)+1=pop P (2*a+(c-3)) (3*a-2) :=
      popDrop b r p (fun _ l v=>same _ (by omega) v)
    rw [NearRim.popAdd P (j:=2*a+k a c) (by omega) (by omega),
      popfull (r:=2*a+k a c) (fun i l v=>(u.left _ (by omega) v).mpr (by omega))] at n
    omega
  by_cases e : z=2*a+(c-2)
  · apply Slide.loss s
    exact ⟨sd,(same _ (by omega) (by omega)).mpr
      ⟨(u.left _ (by omega) (by omega)).mpr (by omega),by omega⟩,fun h=> h.1.2 (.inl e),
      (same _ (by omega) (by omega)).mpr ⟨(u.left _ (by omega) (by omega)).mpr (by omega),by omega⟩,
      even,top,cap⟩
  exact Pen.quiet s (lowLaw s) (Table.highRule s) (common s).hall (Table.shortRule s) (Table.double s) (Table.origin s) (l:=1) (P:=Q)
    ⟨sd,even,fun _=>(same _ (by omega) (by omega)).mpr
      ⟨(u.left _ (by omega) (by omega)).mpr (by omega),Ne.symm e⟩,top,cap⟩

theorem Cover.pen (s : Size a c) (u : Cover a c P) (roof : ¬P (3*a-1))
    (tail : pop P (2*a+k a c) (3*a-2)%2=0)
    (guard : P (2*a+k a c+1) → P (3*a-4) → P (3*a-5))
    (p : P z) (b : 2*a+(c-3)≤z) (r : z≤2*a+k a c+1) :
    pair a c P z (2*a-2) := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl
  apply u.penRaw s tail p b (by omega) _ (fun x y=>⟨guard x y,by omega⟩)
  intro i q d
  have ne : i≠3*a-1:=fun e=>roof (e ▸ q)
  have :=u.high _ q (by omega);omega

#print axioms Cover.pen

end
end NearPass.Index
