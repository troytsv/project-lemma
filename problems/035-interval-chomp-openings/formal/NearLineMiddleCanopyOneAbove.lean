import NearLineMiddleCanopyOnePen
namespace NearPass.Index
open Interval NearRim Hall Band Anchor Two Single
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q R : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500


theorem Canopy.upperPair (s : Size a c) (u : Canopy a c P)
    (b : 3*a≤x) (p : P x) : Answer a c (Canopy a c) (cut a c P x) := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl
  have r := u.high _ p b
  obtain ⟨y,v,w,q,d⟩ : ∃ y, 3*a≤y ∧ y<4*a-3 ∧ P y ∧ y≠x := by
    apply Classical.byContradiction;intro n
    have h : pop P (3*a) (4*a-3)=1 := popSingle b r.2 p
      (fun i l e g=>Classical.byContradiction (fun m=>n ⟨i,l,e,g,m⟩))
    have :=u.even;omega
  let Q:=duo a c P x y
  have eq : ∀ i,i<3*a → (Q i ↔ P i) := fun _ _=>duoSame (by omega) (by omega) (by omega) (by omega)
  have t : far a c Q=far a c P := popEq (fun _ _ j=>eq _ j)
  have e:=duoCount (a:=a) p q d.symm b r.2 v w (by omega) c
  have :=u.even;have :=u.tail
  have k : Canopy a c Q := by
    refine ⟨⟨duoFrame u.toFrame (by omega) (by omega),fun _ h r=>(eq _ (by omega)).mpr (u.row _ h r),
      fun _ h r=>(eq _ (by omega)).trans (u.left _ h r),(eq _ (by omega)).mpr u.start,
      fun _ p=>u.high _ p.1.1⟩,fun _ h r p=>u.upper _ h r p.1.1,
      fun p q=>(eq _ (by omega)).mpr (u.guard p.1.1 q.1.1),by omega,?_⟩
    unfold Q;omega
  exact .inr ⟨y,survives q d (by omega),k⟩

theorem Canopy.interior (s : Size a c) (u : Canopy a c P)
    (b : 2*a+k a c+1<x) (r : x<3*a-2) (p : P x) (q : P (2*a+k a c+1)) :
    Answer a c (Canopy a c) (cut a c P x) := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl
  let y:=2*a+k a c+1
  let Q:=duo a c P x y
  have same : ∀ i, i≤2*a+k a c → (Q i ↔ P i) :=by
    intro i g;unfold Q y;exact duoSame (by omega) (by omega) (by omega) (by omega)
  have e : far a c Q+2=far a c P:=duoCount p q (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) c
  have cap : ∀ i, Q i → i<3*a :=by
    intro i h;by_cases v:i<3*a
    · exact v
    have :=u.high _ h.1.1 (by omega)
    have g:=h.2;unfold D y at g;omega
  have :=u.tail
  have n : Canopy a c Q := by
    refine ⟨⟨duoFrame u.toFrame (by omega) (by omega),
      fun _ h r=>(same _ (by omega)).mpr (u.row _ h r),
      fun _ h r=>(same _ (by omega)).trans (u.left _ h r),
      (same _ (by omega)).mpr u.start,
      fun _ p v=>by have := cap _ p;omega⟩,fun _ h r p=>u.upper _ h r p.1.1,
      fun p _=>False.elim (p.2 (.inl rfl)),by omega,?_⟩
    rw [pop0 (by intro i h l t;have :=cap _ t;omega)]
  exact .inr ⟨_,survives q (by omega) (by omega),n⟩

#print axioms Canopy.interior

end
end NearPass.Index
