import ArchLensAll
import ArchBeamChain
import ArchBankExact
namespace Current.Wide.Arch
open Interval Watch
noncomputable section
variable {a c k n i j r h g m u t x y b : Nat} {P Q : Pos}
namespace Gate
open Profile CapeRead Relay
set_option maxHeartbeats 1800000
variable {d L e z p : Nat}
structure Rail (a c k n d L : Nat) (P : Pos) : Prop extends Room a c (3*a+n) P where
  width : (d=k+1 ∧ L=k) ∨ (d=k ∧ (L=k-1 ∨ L=k-2)) ∨ (d=k-2 ∧ L=k-3)
  line : ∀ y, 3*a≤y → y≤3*a+k → (P y ↔ y≠3*a+d)
  layer : ∀ y, 4*a≤y → y≤4*a+k → (P y ↔ 4*a<y ∧ y≤4*a+L)

theorem Rail.qcount (h : Rail a c k n d L P) (r : j≤k+1) :
    pop P (3*a) (3*a+j)=if j≤d then j else j-1 := by
  split
  · rw [popfull (fun y l u=>(h.line y l (by omega)).mpr (by omega))];omega
  have e:=popDrop (P:=fun _=>True) (Q:=P) (by omega : 3*a≤3*a+d)
    (by omega : 3*a+d<3*a+j) trivial (by intro z i e;rw [true_and,h.line z i (by omega)])
  rw [popfull (fun _ _ _=>trivial)] at e;omega

theorem Rail.acount (h : Rail a c k n d L P) (r : j≤k+1) (l : 0<i) :
    pop P (4*a+i) (4*a+j)=min j (L+1)-i := by
  have t:=h.width
  rw [popRestrict (t:=4*a+min j (L+1)) (P:=fun _=>True) (by omega)
    (by intro y b u;rw [true_and,h.layer _ (by omega) (by omega)];omega),
    popfull (fun _ _ _=>trivial)]
  omega

theorem Rail.inner (s : Size a c k n) (w : 2*n≤k+1) (h : Rail a c k n d L P)
    (l : 2≤j) (r : j<n) (e : j%2=0) :
    pop P (4*a) (4*a+j)%2=1 := by
  have :=s.big;have :=h.width
  rw [popFront P (by omega : 4*a<4*a+j),
    bit0 (show ¬P (4*a) from fun p=>Nat.lt_irrefl _ ((h.layer _ (by omega) (by omega)).mp p).1),
    h.acount (by omega) (by omega)]
  omega

theorem Rail.slots (s : Size a c k n) (o : n%2=1) (w : 2*n≤k+1) (h : Rail a c k n d L P)
    (l : n≤j) (r : j≤k+1) (q : pop P (3*a) (3*a+j)%2=0) :
    pop P (4*a+(j-n)) (4*a+j)%2=1 := by
  have :=s.big;have :=h.width;have :=s.odd
  rw [h.qcount r] at q
  have e:n<j:=by split at q <;>omega
  rw [h.acount r (by omega)]
  split at q <;>omega

theorem Rail.bottom (s : Size a c k n) (o : n%2=1) (w : 2*n≤k+1)
    (h : Rail a c k n d L P) : Answer a c P (3*a) (2*a+n) := by
  have :=s.sum;have :=s.offset;have :=s.big;have :=h.width
  apply Answer.flip _ (by unfold D;omega)
  apply Lens.takeStart s o h.toRoom (Nat.le_refl _) (Nat.le_refl _) (by omega)
  rw [h.qcount (by omega),ite_eq_left (by omega),o]

theorem Rail.one (s : Size a c k n) (o : n%2=1) (h : Rail a c k n d L P)
    (g : P (4*a-1)) : Answer a c P (3*a+1) (2*a+(n-1)) := by
  have :=s.sum;have :=s.offset;have :=s.big;have :=s.wide
  have z:Upper.Arc a c k n (n-1) n 1 P:=by
    refine ⟨h.toRoom,fun q=>Nat.lt_irrefl _ ((h.layer _ (by omega) (by omega)).mp q).1,
      by omega,by omega,.inl rfl,.inr ⟨rfl,by omega⟩,?_⟩
    intro i l r
    rw [show 3*a+k+i=4*a-1 by omega];exact iff_of_true g r
  exact (z.reply s (acceptsAll s o) (by omega)).flip (by unfold D;omega)
#print axioms Rail.slots
#print axioms Rail.one
end Gate
end
end Current.Wide.Arch

