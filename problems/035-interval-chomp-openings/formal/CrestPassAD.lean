import CrestPassAFan
namespace Current.Wide.Arch.CrestPass
open Interval Watch Profile CrestRead
noncomputable section
variable {a c k n r m i j x y s b : Nat} {P : Pos}
set_option maxRecDepth 5000
set_option maxHeartbeats 1500000

namespace Incline
open CoastPass
variable {t : Nat}

theorem transferD {R : Pos} (sz : Size a c k n) (f : Room a c (3*a) P)
    (g : Room a c (3*a) R) (u : t<n) (w : 3*n≤k+1)
    (y₀ : y=k ∨ y=k+n)
    (sameQ : ∀ z, z<t ∨ k<z ∧ z<k+n → (P (3*a+z) ↔ R (3*a+z)))
    (v : Answer a c R (2*a+t) (2*a+y)) :
    Answer a c P (2*a+t) (2*a+y) := by
  have :=sz.wide;have :=sz.big;have :=sz.offset;have :=sz.sum
  refine f.pairOn (by omega) (by omega) (by omega) (by omega) v.2.1.2 ?_
  suffices duo a c P (2*a+t) (2*a+y)=duo a c R (2*a+t) (2*a+y) by
    rw [this];exact v.2.2
  funext z;apply propext
  have eq (b : ¬D a c (2*a+t) z) (d : ¬D a c (2*a+y) z) : P z ↔ R z := by
    by_cases e : z<3*a
    · exact ⟨fun p=>lowFull sz g z e (f.ok.1 _ p),fun p=>lowFull sz f z e (g.ok.1 _ p)⟩
    obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 3*a≤z)
    exact sameQ j (by unfold D at *; omega)
  exact ⟨fun p=>⟨⟨(eq p.1.2 p.2).mp p.1.1,p.1.2⟩,p.2⟩,
    fun p=>⟨⟨(eq p.1.2 p.2).mpr p.1.1,p.1.2⟩,p.2⟩⟩

theorem skipD (sz : Size a c k n) (e : n%2=0) (l : 10≤n) (w : 3*n≤k+1)
    (h : Fan a c k n i P) (v : i<t) (u : t<n) : ¬goodAt a c off P (2*a+t) := by
  have :=sz.big;have :=sz.offset;have :=sz.sum;have :=h.atI
  let R:=duo a c (Physical.Board a c) (3*a+i) (3*a+k)
  have root := frontRoom sz.region (by omega : 2*a≤4*a) (whole _ _ _ (Physical.Board a c))
  have base : Room a c (3*a) (Physical.Board a c) :=
    ⟨root.toReady,fun _ d g=>root.haveAt _ d (by omega)⟩
  have f : Room a c (3*a) R := kept sz base (by omega) (by omega)
  have q (z) (b : z<a) : R (3*a+z) ↔ z≠i ∧ z≠k ∧ (z≠k+n ∨ R (3*a+(k+n))) := by
    have present : R (3*a+(k+n)) := ⟨⟨root.haveAt _ (by omega) (by omega),
      by unfold D;omega⟩,by unfold D;omega⟩
    constructor
    · intro p
      exact ⟨fun g=>p.1.2 (.inl (by omega)),fun g=>p.2 (.inl (by omega)),.inr present⟩
    rintro ⟨g,d,_⟩
    exact ⟨⟨root.haveAt _ (by omega) (by omega),by unfold D;omega⟩,by unfold D;omega⟩
  have agree (z) (b : z<t ∨ k<z ∧ z<k+n) : P (3*a+z) ↔ R (3*a+z) := by
    rw [h.q z (by unfold Zone;omega) (by omega),q _ (by omega)]
    omega
  by_cases p : t%2=0
  · exact (transferD sz h.f f u w (.inl rfl) agree
      (attackEven sz e l w f (by omega) (by omega) (by omega) (.inl rfl) q v u p)).reject
  exact (transferD sz h.f f u w (.inr rfl) agree
    (attackOdd sz e l w f (by omega) (by omega) (by omega) (.inl rfl) q v u (by omega))).reject

#print axioms skipD
end Incline
end
end Current.Wide.Arch.CrestPass
