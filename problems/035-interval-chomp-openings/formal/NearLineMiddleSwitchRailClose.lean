import NearLineMiddleSwitchRailAbove
import NearLineMiddleAnchorGapArch
import NearLineMiddleProtectedClose
namespace NearPass.Switch.Rails
open Interval NearRim Hall Band
noncomputable section
variable {a c i j t b l m r x y z d w v h q u b1 h1 : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

open Anchor hiding Packet Wing

theorem solved (s : Size a c) (f : Family a c P) : Loss a c off P := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  apply solve (Family a c) _ f
  rintro Q (⟨h,y,r,f⟩|⟨y,r,f⟩)
  · have :=f.low;have :=f.span;have :=f.before;have :=f.pos;have :=f.top
    have wl : ArchLaw a c := Anchor.Gap.archLaw s (lowLaw s) (Table.highRule s) (common s).hall (Table.shortRule s)
      (Table.prot s) (Table.double s) (Table.origin s)
      (extendedE s (lowLaw s) (Table.highRule s) (common s).hall)
    exact ⟨fun z p=>by have :=f.roof z p;omega,
      f.free s (by omega) (by omega) (.inl (f.counts s).1),
      fun _ j p=>f.answer s wl j p⟩
  have :=f.low;have :=f.le;have :=f.top
  exact ⟨fun z p=>by have :=f.roof z p;omega,
    f.free s (by omega) (by omega) (.inr f.evenR),
    fun _ j p=>f.answer s (lowLaw s) (Table.highRule s) (common s).hall (Table.origin s) j p⟩

theorem barsLaw (s : Size a c) : Index.BarsLaw a c := by
  intro P h y f
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.lo;have := f.odd;have := f.hi;have := f.second;have :=f.oddB;have :=f.edge
  have row : ∀ i,i<a → i≠h → i≠y → P (a+i) := fun i d b e=>(f.row _ (by omega) (by omega)).mpr (by omega)
  have gap : ¬P (a+h) := fun p=>((f.row _ (by omega) (by omega)).mp p).1 rfl
  have g : Post a c y h P := by
    refine ⟨f.toFrame,f.edge,f.oddB,fun z l v=>(f.row z (by omega) v).mpr (by omega),
      fun i d=> row _ (by omega) (by omega) (by omega),gap,
      fun p=>((f.row _ (by omega) (by omega)).mp p).2 rfl,row _ (by omega) (by omega) (by omega),
      fun i l v=>row _ (by omega) (by omega) (by omega),
      fun i d=>by rw [f.near _ (by omega) (by omega)];omega,f.far,?_,?_,
      fun p=>by have := (f.upper _ (by omega)).mp p;omega⟩
    · unfold Anchor.far
      by_cases u : 2*a+k a c+(y+1)≤3*a-5
      · rw [Gap.add _ (j:=2*a+k a c+(y+1)) (by omega) (by omega),
          pop0 (r:=2*a+k a c+(y+1)) (by intro z l v p;have :=f.far _ l (by omega) p;omega),
          Gap.add _ (l:=2*a+k a c+(y+1)) (j:=3*a-5) (by omega) (by omega),
          pop0 (l:=3*a-5) (by intro z l v p;have :=f.far _ (by omega) v p;omega)]
        have :=f.block.even (by omega);omega
      rw [pop0 (by intro z l v p;have := f.far _ l v p;omega)]
    intro z p
    by_cases j : z<3*a
    · omega
    have := (f.upper _ (by omega)).mp p;omega
  apply solved s
  left;refine ⟨h,y,h,g,f.lo,f.odd,f.second,by omega,.inl rfl,f.odd,?_,
    ⟨row _ (by omega) (by omega) (by omega),row _ (by omega) (by omega) (by omega)⟩,gap,?_,?_,?_⟩
  · intro i l v _;omega
  · intro i l v _
    rw [f.row _ (by omega) (by omega),f.row _ (by omega) (by omega)];omega
  · intro i l v _
    rw [f.upper _ (by omega),f.upper _ (by omega)];omega
  intro _
  rw [f.upper _ (by omega),f.upper _ (by omega)];omega

#print axioms solved
#print axioms barsLaw
end
end NearPass.Switch.Rails
