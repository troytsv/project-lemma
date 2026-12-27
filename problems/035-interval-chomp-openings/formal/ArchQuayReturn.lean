import ArchQuayTipMoves
namespace Current.Wide.Arch
open Interval Watch
noncomputable section
variable {a c k n i j r h g m u t x y b : Nat} {P Q : Pos}
namespace Quay
open Profile CapeRead Relay
set_option maxHeartbeats 1500000
theorem Tips.middle (s : Size a c k n) (o : n%2=1) (v : n<k) (f : Foundation a c k n)
    (h : Tips a c k n P) (l : 2*a+3≤x) (r : x≤2*a+n+1) :
    Answer a c P x (2*a+k) := by
  have :=s.sum;have :=s.offset;have :=s.odd;have :=s.big
  let Q:=duo a c P x (2*a+k)
  have p:P x:=(h.Drow _ (by omega) (by omega)).mpr (by omega)
  have q:P (2*a+k):=(h.Drow _ (by omega) (by omega)).mpr (by omega)
  have e (z) (i : 2*a≤z) (j : z<3*a) (d : z≠2*a+2) (w : z≠x) (b : z≠2*a+k) : Q z :=
    ⟨⟨(h.Drow _ i j).mpr d,by unfold D;omega⟩,by unfold D;omega⟩
  have y (z) (i : 3*a≤z) (j : z<4*a) : Q z ↔ z<3*a+2 := by
    by_cases t : z<3*a+k+3
    · unfold Q duo cut D;rw [h.Qrow _ i t];omega
    exact iff_of_false (fun g=>g.2 (by unfold D;omega)) (by omega)
  refine ⟨p,⟨q,by unfold D;omega⟩,f Q ?_⟩
  refine ⟨(h.toReady.keep s (by omega)).keep s (by omega),?_,
    e _ (by omega) (by omega) (by omega) (by omega) (by omega),
    iff_of_true (e _ (by omega) (by omega) (by omega) (by omega) (by omega))
      (e _ (by omega) (by omega) (by omega) (by omega) (by omega)),
    (fun i _ _=>e _ (by omega) (by omega) (by omega) (by omega) (by omega)),
    fun _=>(y _ (by omega) (by omega)).mpr (by omega),?_,?_⟩
  · intro z u
    have :=h.limit _ u.1.1
    exact Nat.le_of_not_gt fun g=>u.2 (by unfold D;omega)
  · have b:=popDrop (P:=fun _=>True) (Q:=P) (by omega : 2*a≤2*a+2)
      (by omega : 2*a+2<3*a) trivial (by intro z i j;rw [true_and,h.Drow _ i j])
    rw [popfull (fun _ _ _=>trivial),show 3*a=2*a+a by omega] at b
    rw [show 3*a=2*a+a by omega]
    exact double s (by omega) (by omega) p (by omega) (by omega) q (by omega) (by omega)
  rw [popRestrict (t:=3*a+2) (P:=fun _=>True) (by omega) (by intro z i j;rw [true_and,y _ i j]),
    popfull (fun _ _ _=>trivial)]
  omega

theorem Tips.remove (s : Size a c k n) (h : Tips a c k n P)
    (l : 3*a+k+3≤x) (r : x<4*a) (p : P x)
    (i : 3*a+k+3≤y) (j : y<4*a) (q : P y) (e : y≠x) :
    Tips a c k n (duo a c P x y) ∧
    pop (duo a c P x y) (3*a+k+3) (4*a)<pop P (3*a+k+3) (4*a) := by
  have :=s.sum;have :=s.offset;have :=s.wide;have :=s.big
  let Q:=duo a c P x y
  have z (t) (b : t<3*a+k+3 ∨ 4*a≤t ∧ t≤4*a+1) : Q t ↔ P t :=
    ⟨fun v=>v.1.1,fun v=>⟨⟨v,by unfold D;omega⟩,by unfold D;omega⟩⟩
  have u:=popDrop (Q:=cut a c P x) l r p (by
    intro t a₁ a₂;unfold cut D; apply and_congr_right;intro;omega)
  have w:=popDrop (Q:=Q) i j (P:=cut a c P x) ⟨q,by unfold D;omega⟩ (by
    intro t a₁ a₂;unfold Q duo cut D;apply and_congr_right;intro;omega)
  have b:=h.parity
  refine ⟨⟨(h.toReady.keep s (by omega)).keep s (by omega),fun t a₁=>h.limit _ a₁.1.1,
    fun t a₁ a₂=>(z t (by omega)).trans (h.Drow _ a₁ a₂),
    fun t a₁ a₂=>(z t (by omega)).trans (h.Qrow _ a₁ a₂),
    (z _ (by omega)).mpr h.za,(z _ (by omega)).mpr h.zb,?_⟩,?_⟩
  · change pop Q _ _ %2=0;omega
  change pop Q _ _ < _;omega
#print axioms Tips.middle
#print axioms Tips.remove
end Quay
end
end Current.Wide.Arch

