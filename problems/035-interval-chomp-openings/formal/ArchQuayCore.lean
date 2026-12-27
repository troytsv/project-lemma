import ArchRelayTest
namespace Current.Wide.Arch
open Interval Watch
noncomputable section
variable {a c k n i j r h g m u t x y b : Nat} {P Q : Pos}
namespace Quay
open Profile CapeRead Relay
set_option maxHeartbeats 1500000
theorem start (s : Size a c k n) (v : Portable a c k n) (h : Room a c b P)
    (l : 2*a≤x) (r : x<b) (u : 2*a≤y) (w : y<b) (d : ¬D a c x y)
    (z : ∀ t, 4*a<t → D a c x t ∨ D a c y t)
    (p : ∀ r m, n+(0+2*r)=k → 3+2*m+4=n →
      inside (joint a k (duo a c P x y)) (tip a (duo a c P x y)) m
      (header m (joint a k (duo a c P x y)) (outside n (slot a (duo a c P x y)) r 3))=1) :
    Answer a c P x y :=
  h.pairOn l r u w d (v ((h.toReady.keep s l).keep s u)
    (fun _ t=>Nat.le_of_not_gt fun g=>(z _ g).elim t.1.2 t.2) p)

theorem initial (s : Size a c k n) (o : n%2=1) (f : Foundation a c k n)
    (h : Room a c b P) (u : 4*a≤b) (l : 2≤j) (r : j≤k-n) :
    Answer a c P (3*a+j) (2*a+k) := by
  have :=s.offset;have :=s.sum;have :=s.big;have :=s.odd;have :=s.wide
  let Q:=duo a c P (3*a+j) (2*a+k)
  have p (y) (d : 2*a≤y) (e : y<3*a) : Q y ↔ y≠2*a+k := by
    unfold Q duo cut D
    rw [and_iff_right (h.haveAt _ d (by omega))];omega
  refine h.pairOn (by omega) (by omega) (by omega) (by omega) (by unfold D;omega) (f Q ?_)
  refine ⟨(h.toReady.keep s (by omega)).keep s (by omega),(fun y q=>?_),
    (p _ (by omega) (by omega)).mpr (by omega),
    iff_of_true ((p _ (by omega) (by omega)).mpr (by omega)) ((p _ (by omega) (by omega)).mpr (by omega)),
    fun i _ _=>(p _ (by omega) (by omega)).mpr (by omega),
    fun _=>⟨⟨h.haveAt _ (by omega) (by omega),by unfold D;omega⟩,by unfold D;omega⟩,?_,?_⟩
  · have z:=q.2;have v:=q.1.2;unfold D at z v;omega
  · have v:=popDrop (P:=fun _=>True) (Q:=Q) (by omega : 2*a≤2*a+k)
      (by omega : 2*a+k<3*a) trivial (by intro z i e;rw [p z i e,true_and])
    rw [popfull (fun _ _ _=>trivial)] at v;omega
  have eq (y) (d : 3*a≤y) (e : y<4*a) : Q y ↔ y≠3*a+j ∧ y<3*a+k := by
    unfold Q duo cut D
    rw [and_iff_right (h.haveAt _ (by omega) (by omega))];omega
  rw [popRestrict (t:=3*a+k) (P:=fun y=>y≠3*a+j) (by omega) eq]
  have w:=popDrop (P:=fun _=>True) (Q:=fun y=>y≠3*a+j) (by omega : 3*a≤3*a+j)
    (by omega : 3*a+j<3*a+k) trivial (by intro z i e;rw [true_and])
  rw [popfull (fun _ _ _=>trivial)] at w;omega

theorem extend (s : Size a c k n) (o : n%2=1) (f : Foundation a c k n)
    (v : Support a c k n) (e : n<k) (h : Room a c b P)
    (u : 4*a+k<b) (l : 1≤i) (r : i≤k) :
    ∃ j, n<j ∧ j≤k+1 ∧ j%2=0 ∧ Answer a c P (4*a+i) (2*a+j) := by
  have :=s.offset;have :=s.sum;have :=s.big;have :=s.odd
  let j:=max (n+1) (i+2-i%2)
  have a₁:n<j := by unfold j;omega
  have a₂:j≤k+1 := by unfold j;omega
  have a₃:j%2=0 := by unfold j;rw [Nat.max_def];split <;>omega
  have a₄:i<j := by unfold j;omega
  have a₅:j-n≤i := by unfold j;omega
  have g:=h.toReady.keep s (by omega : 2*a≤4*a+i)
  have x : Room a c (4*a) (cut a c P (4*a+i)) :=
    ⟨g,fun z i w=>⟨h.haveAt _ i (by omega),by unfold D;omega⟩⟩
  refine ⟨j,a₁,a₂,a₃,h.haveAt _ (by omega) (by omega),?_⟩
  rw [duo]
  change goodAt a c off (cut a c P (4*a+i)) (2*a+j)
  rw [longCase s o e f v x (Nat.le_refl _) a₁ a₂ a₃]
  have m:=popDrop (Q:=cut a c P (4*a+i)) (by omega : 4*a+(j-n)≤4*a+i)
    (by omega : 4*a+i<4*a+j) (h.haveAt _ (by omega) (by omega)) (by
      intro z l t;unfold cut D;apply and_congr_right;intro;omega)
  rw [popfull (fun z d w=>h.haveAt z (by omega) (by omega))] at m;omega
#print axioms initial
#print axioms extend
end Quay
end
end Current.Wide.Arch

