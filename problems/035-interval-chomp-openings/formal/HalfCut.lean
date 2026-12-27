import RoofEnd
namespace Layers
open Interval
noncomputable section
variable {a c r x y v w t j b i k n : Nat} {P Q : Board}

variable {m : Nat}
theorem Base.cutTop (s : Base a c r m P) (l : x<m) (k : Nat) :
    top a (cut a c P x) k ↔ top a P k ∧ k<x := by
  have := s.length; have := s.away; have := s.cm
  exact ⟨fun p => ⟨p.1,(cutFloor s.toCeiling (by omega) p).1⟩,fun p =>
    ⟨p.1,by have := p.2; unfold D; omega⟩⟩

theorem Base.arch (σ : Pass a c) (s : Base a c r m P) (h : x<m) (e : pair a r P x) (f : T a P 0)
    (k : num a (cut a c P x)%2=0)
    (no : ¬(T a P (a-1) ∧ top a P 0)) :
    Loss a c σ.J (cut a c P x) := by
  have := s.length; have := s.away; have := s.size
  have := (pair.ext s.toParams (by omega) e).1
  have := s.down; have := s.a0
  have := bd (a:=a) (by omega) (s.floor x (by omega)) c
  apply (σ.attack s (by omega) h).mpr
  refine Layers.arch (r:=r) (m:=m) ⟨⟨⟨s.stay _,?_⟩,?_,?_,?_⟩,by omega,?_,?_,k,?_⟩
  · intro j p; have := (s.cutTop h j).mp p; omega
  · intro i l p j u b q
    have := (hitLow s.toRange (by omega) l).mp p
    have := (hitHigh s.toRange (by omega) (by omega) u b).mp q
    omega
  · exact (hitLow s.toRange (by omega) (by omega)).mpr ⟨f,by omega⟩
  · intro j l p; have := (hitLow s.toRange (by omega) l).mp p; omega
  · rw [leftAfter s.toRange (by omega) (by omega),e.1]
  · rw [rightAfter s.toRange (by omega) (by omega),e.2]
  · intro p q; exact False.elim (no ⟨p.1,q.1⟩)

theorem Base.cPair (σ : Pass a c) (s : Base a c r m P) (h : x<m) (e : pair a r P x) (f : T a P 0)
    (k : num a (cut a c P x)%2=1) (p : top a (cut a c P x) i)
    (z : i=0 ∨ ¬T a P (a-1) ∨ ¬top a P 0) :
    Loss a c σ.J (duo a c P x (2*a+i)) := by
  have := s.length; have := s.away; have := s.size
  rw [swap]
  have l : x≤a := by omega
  have := numCut (s.stay _) p
  apply (s.up (x:=2*a+i) (by omega)).arch σ h (e.onTop l _ _)
    (((keepAB _ _ _ _).2 0 s.posA).mpr f)
  · change num a (duo a c P (2*a+i) x)%2=0
    rw [swap]; unfold duo; omega
  rintro ⟨q,t⟩
  rcases z with z|z|z
  · exact t.2 (.inl (by rw [z]))
  · exact z q.1
  exact z t.1

theorem Base.opposition (σ : Pass a c) (s : Base a c r m P) (v : x≤r) (f : T a P 0)
    (k : pair a r P x → num a (cut a c P x)%2=1) : failed a c σ.J P x := by
  by_cases e : pair a r P x
  · obtain ⟨d,l⟩ := pair.ext s.toParams v e
    have n := k e
    by_cases t : top a P 0
    · have p := (s.cutTop l 0).mpr ⟨t,d⟩
      exact reply p (s.cPair σ l e f n p (.inl rfl))
    obtain ⟨i,_,_,p⟩ := popPoint (show num a (cut a c P x)≠0 by omega)
    exact reply p (s.cPair σ l e f n p (.inr (.inr t)))
  exact σ.early s v (s.early v e)

theorem Base.prefixC (s : Base a c r m P) (h : x<m) :
    num a (cut a c P x)=pop (top a P) 0 x := by
  have := s.length
  unfold num
  rw [Gap.add _ (j:=x) (by omega) (by omega),pop0 (l:=x) (r:=a)
    (by intro i k _ p; have := (s.cutTop h i).mp p; omega), Nat.add_zero]
  apply popEq; intro i _ d; rw [s.cutTop h,and_iff_left d]
#print axioms Base.opposition
end
end Layers
