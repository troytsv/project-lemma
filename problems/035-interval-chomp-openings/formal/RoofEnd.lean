import FlatRoof
namespace Layers
open Interval
noncomputable section
variable {a c r x y v w t j b i k n : Nat} {P Q : Board}

variable {m : Nat}
theorem touches (s : Ceiling a c r m P) (j k : Nat) (p : top a P k) (d : j≠k) :
    top a (cut a c P (2*a+j)) k := by
  have := s.bound (2*a+k) p; have := s.rd
  exact ⟨p,by unfold D; omega⟩

theorem FlatRoof.keep (s : FlatRoof a c r m P) (i) :
    Deck a c r m (cut a c P (2*a+i)) ∧ safe a r (cut a c P (2*a+i)) ∧
    transverse a r m (cut a c P (2*a+i)) ∧ T a (cut a c P (2*a+i)) 0 ∧
    T a (cut a c P (2*a+i)) 1 ∧ 4<totalB a (cut a c P (2*a+i)) := by
  have := s.size; have := s.length
  have e := (keepAB a c i P).2
  refine ⟨s.top _,?_,s.back.keep s.toParams i,(e 0 s.posA).mpr s.z,(e 1 (by omega)).mpr s.one,?_⟩
  · intro x l h
    have := s.rd
    apply s.how x l
    unfold pair left right at h
    rw [popEq (Q:=T a P) (l:=0) (r:=x) (fun j _ k => e j (by omega)),
      popEq (Q:=T a P) (l:=r+x) (r:=a) (fun j _ k => e j k)] at h
    exact h
  rw [totalB,popEq (Q:=T a P) (fun j _ h => e j h)]
  exact s.sizeB

theorem flatRoof (σ : Pass a c) (s : FlatRoof a c r m P) : Loss a c σ.J P := by
  refine σ.steps (F:=FlatRoof a c r m) s (fun _ q => σ.intact q.toParams q.floor) (n:=2*a+r) (fun _ q => q.bound) ?_
  intro Q z x p ih
  by_cases e : x<a
  · by_cases h : x≤r
    · exact σ.early z.toBase h (z.early h (z.how x h))
    exact z.farSide σ (by omega) e z.back
  by_cases h : x<2*a
  · obtain ⟨i,rfl⟩ : ∃ i, x=a+i := ⟨x-a,by omega⟩
    exact z.moveB σ (by omega) p
  obtain ⟨i,rfl⟩ : ∃ i, x=2*a+i := ⟨x-2*a,by omega⟩
  have u : i<a := by have := z.bound (2*a+i) p; have := z.rd; omega
  have n := numCut z.toCeiling (j:=i) p
  obtain ⟨j,_,_,t,d⟩ := popOther (by omega) u (show top a Q i from p) z.sizeC
  have y := touches z.toCeiling i j t (Ne.symm d)
  have n2 := numCut (z.stay _) y
  obtain ⟨v,g,l,m0,m1,r0⟩ := z.keep i
  have := z.sizeC
  apply reply y
  have keep (R : Board) (i : Nat) : centers a m r (cut a c R (2*a+i)) = centers a m r R := by
    have := z.rd
    rw [centers,centers,popEq (Q:=T a R) (fun b _ k => (keepAB _ _ _ _).2 b (by omega))]
  refine ih _ y ⟨v.top _,by rw [duo,keep,keep]; exact z.paid,?_,l.keep z.toParams j,?_,?_,?_,by unfold duo; omega⟩
  · intro k b f
    have := z.rd
    have e := (keepAB a c j (cut a c Q (2*a+i))).2
    apply g k b
    unfold duo pair left right at f
    rw [popEq (Q:=T a (cut a c Q (2*a+i))) (l:=0) (r:=k) (fun j _ k => e j (by omega)),
      popEq (Q:=T a (cut a c Q (2*a+i))) (l:=r+k) (r:=a) (fun j _ k => e j k)] at f
    exact f
  · exact ((keepAB _ _ _ _).2 _ s.posA).mpr m0
  · have := z.length; have := z.size
    exact ((keepAB _ _ _ _).2 _ (by omega)).mpr m1
  unfold duo
  rw [totalB,popEq (Q:=T a (cut a c Q (2*a+i))) (fun b _ k => (keepAB _ _ _ _).2 b k)]
  exact r0
#print axioms flatRoof
end
end Layers
