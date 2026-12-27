import Pier
namespace Layers
open Interval
noncomputable section
variable {a c r x y v w t j b i k n : Nat} {P Q : Board}

variable {m : Nat}
variable {e : Nat}

theorem Shelf.roofBand (s : Shelf a c r m P) (l : m≤j) (u : j≤r) (i) :
    drop2 a c P i j=drop2 a c (tuck a r P) i j := by
  funext x; apply propext
  refine ⟨fun q => ⟨⟨⟨q.1.1,?_⟩,q.1.2⟩,q.2⟩,fun q => ⟨⟨q.1.1.1,q.1.2⟩,q.2⟩⟩
  have := s.bound x q.1.1; have := s.length; have := s.cm
  have := q.2; unfold D at *; omega

theorem Shelf.fall (s : Shelf a c r m P) (l : x≤r) (j : Nat) :
    duo a c P j x=duo a c (tuck a r P) j x := by
  rw [swap,swap a c j x (tuck a r P)]
  unfold duo
  rw [s.early l]

theorem Pier.start (σ : Pass a c) (s : Pier a c r m e P) (h : e+i=1) (t : T a P (a-1)) :
    failed a c σ.J P (a+i) := by
  have := s.away; have := s.big; have := s.length; have := s.em
  have d := s.trim.up (x:=a+i) (by omega)
  let Q := cut a c (tuck a r P) (a+i)
  have n : endRow a Q := by
    intro j p
    have := (s.lowTop _).mp p.1
    have := cutB s.trim.toCeiling (by omega) p; omega
  have v : i<a := by omega
  have g : T a Q 2 := (topMove v (by omega)).mpr ⟨s.get (by omega) (by omega),by omega⟩
  have f : Layers.first a r Q 2 := by
    refine ⟨by omega,g,?_⟩
    intro j w p
    have y := (topMove v (by omega)).mp p
    have := (s.rest _ (by omega)).mp y.1.1; omega
  have wl : Layers.left a Q (m-1)%2=1 := by
    have y := s.left (x:=m-1) (by omega) (by omega)
    have := losePop (u:=m-1) (l:=0) (c:=c) (by omega)
      (s.get (i:=i) (by omega) (by omega)) (by omega) (by omega)
    unfold Layers.left at *; unfold Q
    omega
  have wr : right a r Q (m-1)=1 := by
    have z := (topMove (c:=c) v (show a-1<a by omega)).mpr
      ⟨(tuckB r (by omega)).mpr t,by omega⟩
    exact popSingle (by omega) (by omega) z (by intro y k l _; omega)
  apply reply (y:=m-1) ⟨s.floor _ (by omega),by unfold D; omega⟩
  rw [s.fall (by omega)]
  apply (σ.attack d (x:=m-1) (by omega) (by omega)).mpr
  exact (testA (d.field n) (by omega) (by omega) (d.floor _ (by omega))).mpr
    (.inr ⟨⟨wl,by rw [wr]⟩,2,f,by rw [d.down]; have := s.a0; have := s.even; omega⟩)

theorem Pier.band0 (σ : Pass a c) (s : Pier a c r m e P) (v : i<a) (p : T a P i) (l : m≤j) (k : j≤r)
    (d : i≠j) (z : e=0) (i0 : 1<i) : failed a c σ.J P (a+i) := by
  have := s.big; have := s.length; have := s.away
  have u : j<a := by omega
  have w := (s.rest j (by omega)).mpr (by omega)
  have f := s.trim.pairB v u ((tuckB _ v).mpr p) ((tuckB _ u).mpr w) d
  apply reply ((topMove v u).mpr ⟨w,Ne.symm d⟩)
  change Loss a c σ.J (drop2 a c P i j)
  rw [s.roofBand l k]
  have n : endRow a (drop2 a c (tuck a r P) i j) := by
    intro x g; have := (s.lowTop x).mp g.1.1; omega
  apply σ.foot f n (s.space v u ((tuckB _ v).mpr p) ((tuckB _ u).mpr w) d)
  apply f.oddMin n
  intro x g
  have := g.le ((Tpair v u (by omega)).mpr ⟨s.get (i:=1) (by omega) (by omega),by omega,by omega⟩)
  have := (s.rest x (by omega)).mp g.2.1.1.1.1; omega
end
end Layers
