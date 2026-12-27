import EvenRayPeriod
import StripShift
namespace CheckRayLengths
open Interval Physical Layers.Ray

theorem shiftMove (a c b n x : Nat) :
    goodAt a c off (Blocks.block b n) x ↔ ∃ i, x=b+i ∧ goodAt a c off (Blocks.seg n) i := by
  have h : Front a c (Blocks.ray b) b (Blocks.block b n) := by
    refine ⟨fun _ p => p.1,?_,?_⟩
    · intro _ d e; unfold Blocks.ray at e; omega
    intro y p i g v; exact ⟨g,by unfold Blocks.block at p; unfold D at v; omega⟩
  have e : slide b allPts (Blocks.block b n)=Blocks.seg n := by
    funext i; apply propext; simp [slide,allPts,Blocks.seg,Blocks.block]
  rw [(Blocks.rayQuiet a c b).gate.moves h (fun j => j),e]

theorem raw : ∀ a c : Nat, 4≤c → 2*c+1≤a → a%2=1 → c%2=0 →
    ∀ b r L : Nat, r=a-(c-1) → L=2*a+r →
    (∀ n, Lost a c (fun j => b≤j ∧ j<b+n) ↔ n%L<a ∧ n%L%2=0) ∧
    (∀ p, (∀ n, Lost a c (fun j => b≤j ∧ j<b+(p+n)) ↔
                 Lost a c (fun j => b≤j ∧ j<b+n)) ↔ L ∣ p) ∧
    (∀ p, (∀ P : Nat → Prop, (∀ j, j<p → P j) →
      (∀ j, P j → ∀ i, i≤j → Sum a c (j-i) → P i) →
      ∀ i, i<p → ∃ y, take a c P i y ∧ Lost a c (take a c (take a c P i) y)) ↔ L ∣ p) ∧
    (∀ n t x : Nat, t=n%L →
      ((b≤x ∧ x<b+n ∧ Lost a c (take a c (fun j => b≤j ∧ j<b+n) x)) ↔
        ∃ i, x=b+(n-t+i) ∧
          ((t<a ∧ i<t ∧ t%2=1) ∨
           (a≤t ∧ t<2*a ∧ i<a ∧ min (t-a) i%2=0 ∧ (t-a-(r+i))%2=0 ∧ (i≤r ∨ t-a≤r)) ∨
           (2*a≤t ∧ (((c-1<i ∧ i≤r ∧ i%2=0) ∧ (t-2*a≤i-(c-1) ∨
               ((t-2*a)%2=1 ∧ t-2*a<i))) ∨
             (i=2*a ∧ r-(c-1)<t-2*a ∧ (t-2*a)%2=0)))))) := by
  intro a c d h oa oc b r L e f
  subst L
  have s : Size a c r (c-1) := ⟨by omega,by omega,by omega,by omega,by omega,by omega⟩
  have g : Region a c := by unfold Region; omega
  have j (n) : Lost a c (fun j => b≤j ∧ j<b+n) ↔ Loss a c off (Blocks.seg n) :=
    (CheckTail.transfer g _).trans (Blocks.shift a c b n)
  refine ⟨fun n => (j n).trans (lengths s n),?_,?_,?_⟩
  · intro p
    rw [←periods s]
    apply forall_congr'; intro n; rw [j,j]
  · intro p; rw [←silent s]; exact Blocks.bridge g p
  intro n t x q
  subst t
  rw [←and_assoc,CheckTail.agree g,CheckTail.transfer g]
  change goodAt a c off (Blocks.block b n) x ↔ _
  rw [shiftMove]
  simp only [moves s]
  constructor
  · rintro ⟨u,rfl,i,rfl,w⟩; exact ⟨i,rfl,w⟩
  rintro ⟨i,rfl,w⟩; exact ⟨_,rfl,i,rfl,w⟩

#print axioms raw
end CheckRayLengths

