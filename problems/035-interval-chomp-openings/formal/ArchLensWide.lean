import ArchLensPass
namespace Current.Wide.Arch
open Interval Watch
noncomputable section
variable {a c k n i j r h g m u t x y b : Nat} {P Q : Pos}
namespace Lens
open Profile CapeRead Relay Cape Mast
set_option maxHeartbeats 1800000
theorem wideFrame (s : Size a c k n) (o : n%2=1) (h : Room a c b P)
    (u : 3*a+n≤b) (l : n<j) (r : j≤k+1) (w : pop P (3*a) (3*a+j)%2=0) :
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
  exact w

theorem takeStart (s : Size a c k n) (o : n%2=1) (h : Room a c b P)
    (u : 3*a+n≤b) (l : n≤j) (r : j≤k+1) (w : pop P (3*a) (3*a+j)%2=1) :
    Answer a c P (2*a+j) (3*a) := by
  have :=s.offset;have :=s.sum;have :=s.wide;have :=s.big;have :=s.odd
  let Q:=duo a c P (2*a+j) (3*a)
  have e (z) (f : 2*a≤z) (g : z<3*a) : Q z ↔ P z ∧ z≠2*a+j := by
    unfold Q duo cut D;rw [and_iff_left (by omega)];apply and_congr_right;intro;omega
  have z (i) (f : 2*a≤i) (g : i<3*a) (t : i≠2*a+j) : Q i :=
    (e i f g).mpr ⟨h.haveAt i f (by omega),t⟩
  refine h.pairOn (by omega) (by omega) (by omega) (by omega) (by unfold D;omega)
    (foundation s o Q ⟨(h.toReady.keep s (by omega)).keep s (by omega),?_,z _ (by omega)
      (by omega) (by omega),iff_of_true (z _ (by omega) (by omega) (by omega))
        (z _ (by omega) (by omega) (by omega)),fun i d f=>z _ (by omega)
        (by omega) (by omega),fun p=>False.elim (p.2 (.inl rfl)),?_,?_⟩)
  · intro x p;have :=p.2;have :=p.1.2;unfold D at *;omega
  · have v:=popDrop (P:=P) (Q:=Q) (by omega : 2*a≤2*a+j) (by omega : 2*a+j<3*a)
      (h.haveAt _ (by omega) (by omega)) e
    rw [popfull (fun z v u=>h.haveAt _ (by omega) (by omega))] at v
    omega
  have m:=popDrop (Q:=Q) (Nat.le_refl (3*a)) (show 3*a<3*a+j by omega)
    (h.haveAt _ (by omega) (by omega)) (by
      intro x d g;unfold Q duo cut
      rw [and_iff_left (a:=P x) (by unfold D;omega)];apply and_congr_right;intro;unfold D;omega)
  rw [Rim.popAdd Q (by omega : 3*a≤3*a+j) (by omega : 3*a+j≤4*a),
    pop0 (P:=Q) (l:=3*a+j) (r:=4*a) (by intro z d g t;exact t.1.2 (by unfold D;omega))]
  omega
#print axioms takeStart
end Lens
end
end Current.Wide.Arch

