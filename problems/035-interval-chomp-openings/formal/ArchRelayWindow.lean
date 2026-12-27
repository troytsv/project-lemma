import ArchRelayLift
namespace Current.Wide.Arch
open Interval Watch
noncomputable section
variable {a c k n i j r h g m u t x y b : Nat} {P Q : Pos}
namespace Relay
open Profile CapeRead
set_option maxHeartbeats 750000
theorem window (s : Size a c k n) (o : n%2=1) (h : Room a c b P)
    (u : 4*a≤b) (l : n<j) (r : j≤k+1) (w : j%2=0) :
    Window a c k n (cut a c P (2*a+j)) := by
  have :=s.offset;have :=s.sum;have :=s.wide;have :=s.big;have :=s.odd
  let Q:=cut a c P (2*a+j)
  refine ⟨h.toReady.keep s (by omega),?_,
    fun x lo hi=>⟨h.haveAt _ (by omega) (by omega),by unfold D;omega⟩,
    ⟨h.haveAt _ (by omega) (by omega),by unfold D;omega⟩,
    ⟨h.haveAt _ (by omega) (by omega),by unfold D;omega⟩,?_,?_⟩
  · intro x p;have g:=p.2;unfold D at g;omega
  · have v:=popDrop (Q:=Q) (by omega : 2*a≤2*a+j) (by omega : 2*a+j<3*a)
      (h.haveAt _ (by omega) (by omega)) (by
        intro z z₁ z₂;unfold Q cut D;apply and_congr_right;intro;omega)
    rw [popfull (fun z v u=>h.haveAt _ (by omega) (by omega))] at v
    change pop Q _ _ %2=0;omega
  rw [popRestrict (P:=P) (t:=3*a+j) (by omega) (by
    intro x f g;unfold cut D;apply and_congr_right;intro;omega)]
  rw [popfull (fun x y z=>h.haveAt _ (by omega) (by omega))];omega

theorem span_eq (s : Size a c k n) (l : n<j) (r : j≤k+1) :
    span a k (cut a c P (2*a+j)) = pop P (4*a+(j-n)) (4*a+j) := by
  have :=s.sum;have :=s.offset;have :=s.wide;have :=s.big
  let Q : Pos :=fun y=>P y ∧ 4*a+(j-n)≤y
  unfold span
  rw [popRestrict (P:=Q) (t:=4*a+j) (by omega) (by
    intro y d e;unfold cut D Q;constructor
    · rintro ⟨p,u⟩;exact ⟨⟨p,by omega⟩,by omega⟩
    rintro ⟨⟨p,u⟩,t⟩;exact ⟨p,by omega⟩)]
  exact popAbove (by omega) fun _ _ _=>Iff.rfl

theorem noOne (s : Size a c k n) (h : Window a c k n P) (z : ¬P (4*a+1))
    (q : span a k P%2=0) : Roof a c k n P := by
  have :=s.big;have :=s.wide
  refine ⟨h.toReady,?_,h.full,h.q0,h.q1,h.below,h.above,?_⟩
  · intro x p;have :=h.bound _ p
    have w : x≠4*a+1 :=fun y=>z (y ▸ p)
    omega
  unfold span at q
  rw [popFront P (by omega : 4*a+1<4*a+k+1),bit0 z,Nat.zero_add] at q
  exact q

theorem removeOne (s : Size a c k n) (h : Window a c k n P) (q : span a k P%2=1) :
    ∃ x, 4*a+1≤x ∧ x≤4*a+k ∧ P x ∧ Roof a c k n (cut a c P x) := by
  have :=s.sum;have :=s.offset;have :=s.wide;have :=s.big
  unfold span at q
  obtain ⟨x,l,r,p,e⟩:∃ x, 4*a+1≤x ∧ x<4*a+k+1 ∧ P x ∧ (P (4*a+1) → x=4*a+1) := by
    by_cases z : P (4*a+1)
    · exact ⟨4*a+1,by omega,by omega,z,fun _=>rfl⟩
    obtain ⟨y,y₁,y₂,v⟩:=popPoint (P:=P) (l:=4*a+1) (r:=4*a+k+1) (by omega)
    exact ⟨y,y₁,y₂,v,fun t=>False.elim (z t)⟩
  have v (y) (u : y<4*a) : cut a c P x y ↔ P y := and_iff_left (by unfold D;omega)
  have w:=popDrop (Q:=cut a c P x) l r p (by
    intro y e d;unfold cut D;apply and_congr_right;intro;omega)
  refine ⟨x,l,by omega,p,noOne s ?_ (fun b=>b.2 (.inl (e b.1))) ?_⟩
  · refine ⟨h.toReady.keep s (by omega),fun y u=>h.bound _ u.1,fun y d g=>
        (v _ (by omega)).mpr (h.full y d g),(v _ (by omega)).mpr h.q0,
        (v _ (by omega)).mpr h.q1,?_,?_⟩
    · rw [popEq (Q:=P) (fun y _ z=>v y (by omega)),h.below]
    rw [popEq (Q:=P) (fun y _ z=>v y z),h.above]
  unfold span;omega

theorem iffNoOne (s : Size a c k n) (o : n%2=1) (f : Foundation a c k n)
    (h : Window a c k n P) (z : ¬P (4*a+1)) :
    Loss a c off P ↔ span a k P%2=0 := by
  refine ⟨?_,fun t=>liftRoof s o f (noOne s h z t)⟩
  intro t
  apply Classical.byContradiction
  intro l
  obtain ⟨x,_,_,p,r⟩:=removeOne s h (by omega)
  exact (Interval.recursion.mp t).2 ⟨x,p,liftRoof s o f r⟩
#print axioms iffNoOne
end Relay
end
end Current.Wide.Arch



