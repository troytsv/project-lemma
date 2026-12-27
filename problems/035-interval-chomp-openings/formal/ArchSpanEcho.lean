import ArchSpanFreeZ
namespace Current.Wide.Arch
open Interval Watch
noncomputable section
variable {a c k n i j r h g m u t x y b : Nat} {P Q : Pos}
namespace Span
open Current.Wide.Arch.Gate
set_option maxHeartbeats 1550000
variable {d L e z p : Nat}

/-- After the central Y cut, its last short interval may be thinned in pairs. -/
structure Echo (a c k : Nat) (P Q : Pos) : Prop extends Room a c (lo a k+a+k) Q where
  low : ∀ j, j<lo a k+2*a+k → (Q j ↔ P j ∧ j≠lo a k+a+k)
  top : ∀ j, lo a k+2*a+k≤j → Q j → lo a k+2*a+2*k+1≤j ∧ j<lo a k+3*a+k
  even : pop Q (lo a k+2*a+2*k+1) (lo a k+3*a+k)%2=0

theorem Echo.floor (s : Data a c k n) (f : Echo a c k P Q) : Floor a c k Q :=
  ⟨f.toReady,fun _ l r=>f.haveAt _ l (by have :=s.ranges;omega)⟩

theorem Echo.zone (s : Data a c k n) (g : Complete a c k P) (f : Echo a c k P Q)
    (l : lo a k≤x) (r : x<lo a k+2*a+k) : Q x ↔ x≠lo a k+a+k := by
  have :=s.ranges
  rw [f.low _ r,and_iff_right (g.haveAt _ (by omega) (by unfold endZ;omega))]

theorem Echo.shared (s : Data a c k n) (f : Echo a c k P Q)
    (l : lo a k≤i) (r : i≤lo a k+k) : cut a c Q i=cut a c P i := by
  have :=s.ranges
  funext j;apply propext
  by_cases u:j<lo a k+2*a+k
  · unfold cut;rw [f.low j u];constructor
    · exact fun h=>⟨h.1.1,h.2⟩
    exact fun h=>⟨⟨h.1,fun e=>h.2 (by unfold D;omega)⟩,h.2⟩
  exact iff_of_false (fun h=>h.2 (by unfold D;omega)) (fun h=>h.2 (by unfold D;omega))

theorem Echo.copy (s : Data a c k n) (f : Echo a c k P Q) (l : lo a k≤i)
    (r : i≤lo a k+k) (d : i<y) (b : Answer a c P y i) : ¬goodAt a c off Q y := by
  have :=s.ranges
  apply retaliate (y:=i) ⟨f.haveAt _ (by omega) (by omega),by unfold D;omega⟩
  rw [Interval.swapped,duo,f.shared s l r]
  have z:=b.2.2
  rw [Interval.swapped] at z;exact z

theorem Echo.upper (s : Data a c k n) (f : Echo a c k P Q)
    (l : lo a k+2*a+k≤x) (p : Q x) (ih : Again a c (Echo a c k P) Q) :
    ¬goodAt a c off Q x := by
  have :=s.ranges
  obtain ⟨u,d⟩:=f.top _ l p
  obtain ⟨y,e,r,z,g⟩:=popOther u d p f.even
  have q : cut a c Q x y:=⟨z,by unfold D;omega⟩
  have h:=drop2 u d e r (by omega) p q
  apply retaliate q;apply ih _ _ p
  refine ⟨⟨(f.toReady.keep s.toSize (by omega)).keep s.toSize (by omega),
    fun _ v t=>(below2 (by omega) (by omega)).mpr (f.haveAt _ v t)⟩,?_,
    fun j e u=>f.top _ e u.1.1,by have :=f.even;omega⟩
  intro j b;rw [below2 (by omega) (by omega),f.low _ b]
#print axioms Echo.upper
end Span
end
end Current.Wide.Arch

