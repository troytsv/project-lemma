import ArchSpanDock
namespace Current.Wide.Arch
open Interval Watch
noncomputable section
variable {a c k n i j r h g m u t x y b : Nat} {P Q : Pos}
namespace Span
open Current.Wide.Arch.Gate
set_option maxHeartbeats 1550000
variable {d L e z p : Nat}

abbrev Complete (a c k : Nat) (P : Pos) := Room a c (endZ a k) P

theorem supply (s : Data a c k n) (f : Complete a c k P) :
    hi a+2*a<endZ a k ∧ Floor a c k P := by
  have :=s.ranges
  exact ⟨by unfold endZ;omega,⟨f.toReady,fun _ l h=>f.haveAt _ l (by unfold endZ;omega)⟩⟩

theorem freeDock (s : Data a c k n) (f : Complete a c k P) (l : hi a<i) (r : i<lo a k+a) :
    Dock a c k i (cut a c P i) ∧ high a k (cut a c P i)=i-hi a ∧
    zCount a k (cut a c P i)=n ∧ cut a c P i (hi a+a) := by
  have :=s.ranges
  obtain ⟨q,g⟩:=supply s f
  have e (j) (u:lo a k≤j) (d:j<endZ a k) : cut a c P i j ↔ ¬D a c i j :=
    and_iff_right (f.haveAt _ (by omega) d)
  refine ⟨⟨floorStep s g (by omega),⟨l,r⟩,?_,?_,?_,?_,?_⟩,?_,?_,(e _ (by omega) (by omega)).mpr (by unfold D;omega)⟩
  · intro j u d;rw [e _ u (by omega)];unfold D;omega
  · intro j u d;rw [e _ (by omega) (by omega)];unfold D;omega
  · intro j u p;have :=p.2;unfold D at *;omega
  · intro j u p;have :=p.2;unfold D at *;omega
  · intro p j u d;have :=p.2
    rw [e _ (by omega) (by unfold endY at d;omega)];unfold endY at d;unfold D at *;omega
  · unfold high
    rw [blockCount (Nat.le_refl _) (by unfold endY;omega : i+a≤endY a k)
      (fun j u d=>by unfold endY at d;rw [e _ (by omega) (by omega)];unfold D;omega)]
    omega
  unfold zCount
  rw [blockCount (by omega : lo a k+2*a≤i+a+k+1) (by unfold endZ;omega : i+2*a≤endZ a k)
    (fun j u d=>by rw [e _ (by omega) d];unfold D;omega)]
  omega

theorem crossZ (s : Data a c k n) (f : Complete a c k P) (l : hi a<i) (r : i<lo a k+a)
    (o : i%2=0) (u : i+a+k<z) (d : z<i+2*a) : Answer a c P i z := by
  have :=s.ranges;obtain ⟨q,_⟩:=supply s f
  obtain ⟨h,e,v,w⟩:=freeDock s f l r
  exact ⟨f.haveAt _ (by omega) (by omega),h.byZ s (by omega) (by omega) w (by omega)
    ⟨f.haveAt _ (by omega) (by unfold endZ;omega),by unfold D;omega⟩⟩

theorem crossW (s : Data a c k n) (f : Complete a c k P) (l : hi a<i) (r : i<lo a k+a)
    (o : i%2=1) : Answer a c P i (hi a+a) := by
  have :=s.ranges;obtain ⟨q,_⟩:=supply s f
  obtain ⟨h,e,_,w⟩:=freeDock s f l r
  refine ⟨f.haveAt _ (by omega) (by omega),h.byW s (by omega) ?_ w⟩
  rw [blockCount (by omega : lo a k+2*a≤i+a+k+1) (Nat.le_refl _) (fun j u d=>by
    unfold cut;rw [and_iff_right (f.haveAt _ (by omega) (by omega))];unfold D;omega)]
  omega

theorem noU (s : Data a c k n) (f : Complete a c k P) (l : hi a<i) (r : i<lo a k+a) :
    ¬goodAt a c off P i := by
  have :=s.ranges
  by_cases o:i%2=1
  · exact (crossW s f l r o).reject
  exact (crossZ s f l r (by omega) (by omega : i+a+k<i+a+k+1) (by omega)).reject
#print axioms noU
end Span
end
end Current.Wide.Arch

