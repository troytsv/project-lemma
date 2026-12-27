import ArchSpanJet
namespace Current.Wide.Arch
open Interval Watch
noncomputable section
variable {a c k n i j r h g m u t x y b : Nat} {P Q : Pos}
namespace Span
open Current.Wide.Arch.Gate
set_option maxHeartbeats 1550000
variable {d L e z p : Nat}

theorem stepLeft (s : Data a c k n) (h : Room a c b P) (full : hi a+2*a≤b)
    (l : lo a k≤x) (d : x≤hi a) (o : x%2=0) (r : x+a+k<y) (u : y<lo a k+2*a) :
    Answer a c P x y := by
  have :=s.ranges
  apply h.pairOn (by omega) (by omega) (by omega) (by omega) (by unfold D;omega)
  have edge (i) (l:hi a+a≤i) (d:i<hi a+2*a) :
      duo a c P x y i ↔ x+a+k+1≤i ∧ i<x+2*a ∧ i≠y := by
    rw [duo_eq,and_iff_right (h.haveAt _ (by omega) (by omega))];unfold Gone D;omega
  have floor:Floor a c k P:=⟨h.toReady,fun _ u v=>h.haveAt _ u (by omega)⟩
  apply Wing.loss s
  refine wingFrom s (shared2 s floor l (by omega)) l d ?_ l (Nat.le_refl _) o Iff.rfl ?_ ?_ ?_
  · intro i d v;rw [duo_eq,and_iff_right (h.haveAt _ (by omega) (by omega))];unfold Gone D;omega
  · intro i d v;rw [duo_eq,and_iff_right (h.haveAt _ (by omega) (by omega))];unfold Gone D;omega
  · intro i l p;have :=p.1.2;have :=p.2;unfold D at *;omega
  refine ⟨?_,?_⟩
  · have f:=cutCount (P:=duo a c P x y) (by omega : hi a+a≤x+a+k+1) (Nat.le_refl _)
      r u (fun i g w=>by rw [edge i g (by omega)];omega)
    omega
  · have f:=blockCount (P:=duo a c P x y) (Nat.le_refl (lo a k+2*a)) (by omega : x+2*a≤hi a+2*a)
      (fun i g w=>by rw [edge i (by omega) w];omega)
    omega

theorem startY (s : Data a c k n) (h : Room a c b P) (full : hi a+2*a≤b) :
    Answer a c P (lo a k+a) (lo a k+1) := by
  have :=s.ranges
  apply h.pairOn (by omega) (by omega) (by omega) (by omega) (by unfold D;omega)
  have floor:Floor a c k P:=⟨h.toReady,fun _ u v=>h.haveAt _ u (by omega)⟩
  apply Wing.loss s
  refine wingFrom (x:=lo a k+1) s (shared2 s floor (by omega) (by omega)) (by omega) (by omega) ?_
    (Nat.le_refl _) (by omega) (by omega) (by omega) ?_ ?_ ?_
  · intro i d v;rw [duo_eq,and_iff_right (h.haveAt _ (by omega) (by omega))];unfold Gone D;omega
  · intro i d v;rw [duo_eq,and_iff_right (h.haveAt _ (by omega) (by omega))];unfold Gone D;omega
  · intro i l p;have :=p.1.2;have :=p.2;unfold D at *;omega
  refine ⟨?_,?_⟩
  · rw [blockCount (by omega : hi a+a≤lo a k+a+k+2) (Nat.le_refl _)
      (fun i l d=>by rw [duo_eq,and_iff_right (h.haveAt _ (by omega) (by omega))];unfold Gone D;omega)]
    omega
  rw [pop0 (fun _ l d p=>by have :=p.1.2;unfold D at *;omega)]

theorem noV (s : Data a c k n) (h : Room a c b P) (full : hi a+2*a≤b)
    (l : lo a k≤x) (d : x≤hi a) : ¬goodAt a c off P x := by
  have :=s.ranges
  by_cases f:x%2=1
  · exact (turn s h (by omega) l d f).reject
  exact (stepLeft s h full l d (by omega) (by omega : x+a+k<x+a+k+1) (by omega)).reject
#print axioms noV
#print axioms startY
end Span
end
end Current.Wide.Arch

