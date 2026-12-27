import ArchSpanShelfLast
namespace Current.Wide.Arch
open Interval Watch
noncomputable section
variable {a c k n i j r h g m u t x y b : Nat} {P Q : Pos}
namespace Span
open Current.Wide.Arch.Gate
set_option maxHeartbeats 1550000
variable {d L e z p : Nat}

/-- The shape left by a single move in U, possibly with holes in the last two rows. -/
structure Dock (a c k i : Nat) (P : Pos) : Prop extends Room a c (lo a k) P where
  inU : hi a<i ∧ i<lo a k+a
  lower : seat a k i P
  fullW : ∀ j, lo a k+a≤j → j<hi a+a → P j
  cap : ∀ y, y<lo a k+2*a → P y → y<i+a
  gap : ∀ y, lo a k+2*a≤y → P y → i+a+k<y ∧ y<i+2*a
  top : P (lo a k+3*a-2) → ∀ j, hi a+a≤j → j<endY a k → P j

theorem Dock.land (s : Data a c k n) (f : Dock a c k i P) (e : high a k P%2=0)
    (z : zCount a k P%2=0) (w : ∀ y, hi a+2*a≤y → P y → P (hi a+a)) :
    Loss a c off P := by
  have :=s.ranges;have :=f.inU
  apply Shelf.loss (i:=i) s
  refine ⟨f.toRoom,f.inU,f.lower,f.fullW,e,?_,z,?_,?_⟩
  · intro p;unfold endY at *
    have :=f.cap _ (by omega) p;omega
  · intro y p;unfold endZ
    by_cases d:y<lo a k+2*a
    · omega
    have :=f.gap _ (by omega) p;omega
  by_cases u:i<hi a+n
  · refine .inl ⟨fun y d p=>by have :=f.cap _ d p;omega,fun y l p=>by have :=f.gap _ l p;omega,?_⟩
    intro p j l r q
    have :=f.gap _ (Nat.le_refl _) p
    have j₁:j<i+a:=f.cap j (by unfold endY at r;omega) q
    have b:high a k P=1:=by
      apply popSingle l r q
      intro t v t₁ r
      have :=f.cap _ (by unfold endY at t₁;omega) r;omega
    omega
  refine .inr ⟨?_,fun p=>⟨?_,f.top p⟩⟩
  · intro y l p
    have :=f.gap y l p
    exact ⟨by omega,w y (by omega) p⟩
  have :=f.gap _ (by omega) p;omega

theorem Dock.byZ (s : Data a c k n) (f : Dock a c k i P) (e : high a k P%2=0)
    (z : zCount a k P%2=1) (w : P (hi a+a)) (l : lo a k+2*a≤x) (p : P x) :
    goodAt a c off P x := by
  have :=s.ranges;have :=f.inU;have :=f.gap x l p
  have same (y) (d:y<lo a k+2*a) : cut a c P x y ↔ P y :=
    and_iff_left (by unfold D;omega)
  refine ⟨p,Dock.land (i:=i) s ⟨floorStep s f.toRoom (by omega),f.inU,?_,?_,
    fun _ r q=>f.cap _ r q.1, fun _ r q=>f.gap _ r q.1,?_⟩ ?_ ?_ (fun _ _ _=>(same _ (by omega)).mpr w)⟩
  · intro y u r;rw [same _ (by omega)];exact f.lower _ u r
  · intro y u r;exact (same _ (by omega)).mpr (f.fullW _ u r)
  · intro q y u r;exact (same _ (by unfold endY at r;omega)).mpr (f.top q.1 y u r)
  · unfold high;rw [popEq (P:=cut a c P x) (Q:=P) (fun y _ r=>same y (by unfold endY at r;omega))];exact e
  have d : zCount a k (cut a c P x)+1=zCount a k P:=by
    apply popDrop l (by unfold endZ;omega) p
    intro y u r;unfold endZ at r;apply and_congr_right;intro _;unfold D;omega
  omega
theorem Dock.byW (s : Data a c k n) (f : Dock a c k i P) (e : high a k P%2=1)
    (z : pop P (lo a k+2*a) (hi a+2*a)%2=0) (w : P (hi a+a)) :
    goodAt a c off P (hi a+a) := by
  have :=s.ranges;have :=f.inU
  have same (y) (d:y<hi a+a) : cut a c P (hi a+a) y ↔ P y :=
    and_iff_left (by unfold D;omega)
  have upper (y) (p : cut a c P (hi a+a) y) : y<hi a+2*a:=by
    by_cases l:lo a k+2*a≤y
    · have :=f.gap _ l p.1;have :=p.2;unfold D at *;omega
    omega
  refine ⟨w,Dock.land (i:=i) s ⟨floorStep s f.toRoom (by omega),f.inU,?_,?_,
    fun _ r q=>f.cap _ r q.1, fun _ r q=>f.gap _ r q.1,?_⟩ ?_ ?_ ?_⟩
  · intro y u r;rw [same _ (by omega)];exact f.lower _ u r
  · intro y u r;exact (same _ r).mpr (f.fullW _ u r)
  · intro q;have :=upper _ q;omega
  · have d : high a k (cut a c P (hi a+a))+1=high a k P:=by
      apply popDrop (Nat.le_refl _) (by unfold endY;omega) w
      intro y u r;unfold endY at r;apply and_congr_right;intro _;unfold D;omega
    omega
  · have j:zCount a k (cut a c P (hi a+a))=pop P (lo a k+2*a) (hi a+2*a):=by
      apply popRestrict (by unfold endZ;omega)
      intro y l r
      exact ⟨fun p=>⟨p.1,upper _ p⟩,fun p=>⟨p.1,by unfold D;omega⟩⟩
    omega
  intro y r q;have :=upper _ q;omega
#print axioms Dock.byZ
#print axioms Dock.byW
end Span
end
end Current.Wide.Arch

