import EvenRayEdge
namespace Layers.Ray
open Interval
noncomputable section
variable {a c r m i j k x y z l h p q u v d t b : Nat} {P Q W : Board}
set_option maxHeartbeats 1900000
set_option maxRecDepth 6000

open Blocks

theorem wholeTwo (s : Size a c r m) (u : t≤a) : Field a c r (seg (a+t)) := by
  refine field s (by intro z h; unfold seg at h; omega) ?_
  intro z h _ d _ _; unfold seg; omega

theorem doubleLow (s : Size a c r m) (u : t≤a) (l : x≤r) :
    goodAt a c off (seg (a+t)) x ↔ min t x%2=0 ∧ (t-(r+x))%2=0 := by
  have := s.am; have := s.m3; have := s.ev; have := s.od
  have b : bot a (seg (a+t))=a-0 := popfull (by intro i _ h; unfold seg; omega)
  have le : left a (seg (a+t)) x=min t x-0 :=
    band (by omega) (by omega) (by intro i _ h; unfold T seg; omega)
  have rt : right a r (seg (a+t)) x=t-(r+x) :=
    band (by omega) (by omega) (by intro i _ h; unfold T seg; omega)
  have p : seg (a+t) x := by unfold seg; omega
  rw [goodAt,and_iff_right p,testA (wholeTwo s u) l (by omega) p]
  constructor
  · rintro (g|⟨_,j,f,e⟩)
    · omega
    have j0 : j≤0 := f.le (by
      have z := f.2.1; unfold T seg at z ⊢; omega)
    omega
  intro g; exact .inl (by omega)

theorem doubleHigh (s : Size a c r m) (u : t≤a) (l : r<x) (v : x<a) :
    goodAt a c off (seg (a+t)) x ↔ t≤r ∧ t%2=0 := by
  have := s.am; have := s.m3; have := s.ev; have := s.od; have := s.rm; have := s.mc
  let W := cut a c (seg (a+t)) x
  have base (z) (k : z<a) : W z ↔ z≠x := by unfold W cut seg D; omega
  have top (z) (k : z<a) : T a W z ↔ z<min t x := by unfold T W cut seg D; omega
  have f : Full a c r W :=
    support s l v (fun z h => by have e := h.1; unfold seg at e; omega) base
      (by intro z h b; rw [top z h] at b; omega)
  have bs := botOne v base
  have g : goodAt a c off (seg (a+t)) x ↔ ok a r W :=
    (and_iff_right (show seg (a+t) x by unfold seg; omega)).trans (full (P:=W) f (by omega))
  have low' : low a r W=min t r-0 :=
    band (by omega) (by omega) (by intro z _ k; rw [top z (by omega)]; omega)
  have high' : high a r W=min t x-r :=
    band (by omega) (by omega) (by intro z _ k; rw [top z k]; omega)
  rw [g]
  constructor
  · rintro ⟨e,b,_⟩
    by_cases k : t≤r
    · omega
    have lf : left a W 1=1-0 := popfull (by intro z _ q; rw [top z (by omega)]; omega)
    have rt : right a r W 1=min t x-(r+1) :=
      band (by omega) (by omega) (by intro z _ q; rw [top z q]; omega)
    exact False.elim (b ⟨1,0,by omega,⟨by omega,by omega⟩,⟨by omega,
      (top 0 (by omega)).mpr (by omega),by intro z d; omega⟩,rfl⟩)
  intro k
  refine ⟨by omega,?_,fun w => by have := w.2.1; omega⟩
  rintro ⟨y,b,_,⟨_,q⟩,_⟩
  have rt : right a r W y=0 := pop0 (by intro z h r'; rw [top z r']; omega)
  omega

end
end Layers.Ray
