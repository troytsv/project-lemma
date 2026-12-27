import ArchSpanEcho
namespace Current.Wide.Arch
open Interval Watch
noncomputable section
variable {a c k n i j r h g m u t x y b : Nat} {P Q : Pos}
namespace Span
open Current.Wide.Arch.Gate
set_option maxHeartbeats 1550000
variable {d L e z p : Nat}

theorem Echo.after (s : Data a c k n) (g : Complete a c k P) (f : Echo a c k P Q)
    (l : lo a k+k<i) (r : i<lo a k+a) :
    Dock a c k i (cut a c Q i) ∧ high a k (cut a c Q i)+1=i-hi a ∧
    zCount a k (cut a c Q i)=lo a k+a-1-i ∧
    pop (cut a c Q i) (lo a k+2*a) (hi a+2*a)=0 ∧ cut a c Q i (hi a+a) := by
  have :=s.ranges
  have e (j) (u:lo a k≤j) (d:j<endZ a k) :
      cut a c Q i j ↔ j≠lo a k+a+k ∧ j<lo a k+2*a+k ∧ ¬D a c i j := by
    by_cases b:j<lo a k+2*a+k
    · unfold cut;rw [f.zone s g u b,and_iff_right b]
    apply iff_of_false _ (by omega)
    intro p;have :=f.top j (by omega) p.1;unfold endZ at d;omega
  refine ⟨⟨floorStep s (f.floor s) (by omega),⟨by omega,r⟩,?_,?_,?_,?_,?_⟩,?_,?_,?_,
    (e _ (by omega) (by unfold endZ;omega)).mpr (by unfold D;omega)⟩
  · intro j u d;rw [e _ u (by unfold endZ;omega)];unfold D;omega
  · intro j u d;rw [e _ (by omega) (by unfold endZ;omega)];unfold D;omega
  · intro j u p;have :=p.2;unfold D at *;omega
  · intro j u p;have :=p.2;unfold D at *;omega
  · intro p;have :=(e _ (by omega) (by unfold endZ;omega)).mp p;omega
  · unfold high
    rw [cutCount (Nat.le_refl _) (by unfold endY;omega : i+a≤endY a k)
      (by omega : hi a+a≤lo a k+a+k) (by omega)
      (fun j u d=>by unfold endY at d;rw [e _ (by omega) (by unfold endZ;omega)];unfold D;omega)]
    omega
  · unfold zCount
    rw [blockCount (by omega : lo a k+2*a≤i+a+k+1) (by unfold endZ;omega : lo a k+2*a+k≤endZ a k)
      (fun j u d=>by rw [e _ (by omega) d];unfold D;omega)]
    omega
  exact pop0 (fun j _ _ p=>by have :=p.2;unfold D at *;omega)

theorem Echo.zTurn (s : Data a c k n) (g : Complete a c k P) (f : Echo a c k P Q)
    (l : lo a k+k<i) (r : i<lo a k+a) (o : i%2=1) :
    Answer a c Q i (lo a k+2*a+k-1) := by
  have :=s.ranges
  obtain ⟨t,e,z,_,q⟩:=f.after s g l r
  exact ⟨f.haveAt _ (by omega) (by omega),t.byZ s (by omega) (by omega) q (by omega)
    ⟨(f.zone s g (by omega) (by omega)).mpr (by omega),by unfold D;omega⟩⟩

theorem Echo.blockX (s : Data a c k n) (g : Complete a c k P) (f : Echo a c k P Q)
    (l : lo a k≤i) (r : i<lo a k+a) : ¬goodAt a c off Q i := by
  have :=s.ranges
  by_cases b:i≤lo a k+k
  · intro p
    rw [goodAt,f.shared s l b] at p
    exact belowY s g r ⟨g.haveAt _ (by omega) (by unfold endZ;omega),p.2⟩
  by_cases o:i%2=1
  · exact (f.zTurn s g (by omega) r o).reject
  obtain ⟨t,e,_,d,q⟩:=f.after s g (by omega) r
  intro p
  exact (Interval.recursion.mp p.2).2 ⟨_,t.byW s (by omega) (by omega) q⟩
#print axioms Echo.blockX
end Span
end
end Current.Wide.Arch

