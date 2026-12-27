import ArchMastChain
import ArchUpperArc
namespace Current.Wide.Arch
open Interval Watch
noncomputable section
variable {a c k n i j r h g m u t x y b : Nat} {P Q : Pos}
namespace Upper
open Profile CapeRead Relay
set_option maxHeartbeats 1800000
theorem oddReturn (s : Size a c k n) (o : n%2=1) (p : Ready a c P)
    (l : 1≤i) (r : i<j) (h : i%2=1) (t : j%2=0) (v : j<n)
    (m : ∀ y, 2*a≤y → y<2*a+j → P y)
    (u : ∀ y, 2*a+k+j<y → y<3*a → P y)
    (q : ∀ y, 3*a≤y → y<3*a+j → P y) :
    Answer a c P (2*a+i) (a+j) := by
  have :=s.sum;have :=s.offset;have :=s.wide;have :=s.odd
  let Q:=cut a c P (2*a+i)
  have one:=m (2*a+i) (by omega) (by omega)
  have z : Q (2*a):=⟨m _ (by omega) (by omega),by unfold D;omega⟩
  have e : Q (3*a):=⟨q _ (by omega) (by omega),by unfold D;omega⟩
  have f (y) (a₁ : 2*a+k+(j+1)≤y) (a₂ : y<3*a) : Q y :=
    ⟨u _ (by omega) a₂,by unfold D;omega⟩
  refine ⟨one,generator s (p.keep s (by omega)) (d:=false) ?_
    (top s o (f _ (by omega) (by omega))) ?_ (by rw [bit1 e];decide)⟩
  · intro y g _ _ b
    have w:y=2*a:=Nat.le_antisymm (Nat.le_of_not_gt fun e=>b _ (Nat.le_refl _) e z) g
    simp;omega
  refine ⟨by omega,by omega,?_,?_,?_⟩
  · rw [popfull f];omega
  · have b:=popDrop (Q:=Q) (by omega : 2*a≤2*a+i) (by omega : 2*a+i<2*a+j) one
      (by intro y g w;unfold Q cut D;apply and_congr_right;intro;omega)
    rw [popfull m] at b
    change pop Q (2*a) (2*a+j)%2=1
    omega
  change pop Q (3*a+1) (3*a+j)%2=0
  rw [popRestrict (t:=3*a+i) (P:=fun _=>True) (by omega) (by
    intro y g w;unfold Q cut D;rw [and_iff_right (q _ (by omega) w),true_and];omega),
    popfull (fun _ _ _=>trivial)]
  omega

structure Lift (a c k n j : Nat) (P : Pos) : Prop extends Ready a c P where
  lo : 2≤j
  hi : j<n
  even : j%2=0
  bound : ∀ x, P x → x<4*a+j
  row : ∀ y, 2*a≤y → y<3*a → (P y ↔ y≠2*a+j)
  first : ∀ y, 3*a≤y → y<3*a+k+j+1 → (P y ↔ y<3*a+j)
  ends : pop P (3*a+k+1) (4*a)%2=0
  roof : pop P (4*a) (4*a+j)%2=0

theorem Lift.plank (s : Size a c k n) (h : Lift a c k n j P) :
    Mast.Plank a c k n j (bare a P) := by
  have :=s.sum;have :=s.offset;have :=s.wide;have :=s.big;have :=h.lo;have :=h.hi;have :=h.even
  refine ⟨⟨⟨fun x p=>h.ok.1 x p.1,?_⟩,fun x u v=>⟨h.gen _ u v,by omega⟩⟩,h.lo,by omega,
    fun _ p=>p.2,?_,fun _=>⟨(h.first _ (by omega) (by omega)).mpr (by omega),by omega⟩,?_,?_⟩
  · intro y p x u l q;exact ⟨h.ok.2 y p.1 x u l q,Nat.lt_of_le_of_lt l p.2⟩
  · intro y g w;rw [bare,h.row _ g w,and_iff_left (by omega)]
  · rw [popRestrict (t:=3*a+j) (P:=fun _=>True) (by omega) (by
      intro y g w;rw [bare,h.first _ g (by omega),and_iff_left (by omega),true_and]),
      popfull (fun _ _ _=>trivial)];omega
  rw [popEq (P:=bare a P) (Q:=P) (r:=4*a) (fun _ _ d=>and_iff_left d),h.ends]

theorem Lift.under (s : Size a c k n) (v : Portable a c k n) (h : Lift a c k n j P)
    (q : x≤2*a ∨ 2*a+n+j≤x ∧ x≤3*a) (p : P x) :
    Play a c off true (cut a c P x) := by
  have :=s.sum;have :=s.offset;have :=s.wide;have :=s.big
  have u : cut a c P x=cut a c (bare a P) x := by
    funext y;apply propext;constructor
    · intro e;refine ⟨⟨e.1,?_⟩,e.2⟩
      have :=h.bound y e.1
      exact Nat.lt_of_not_ge fun w=>e.2 (by unfold D;omega)
    exact fun e=>⟨e.1.1,e.2⟩
  rw [u]
  cases (h.plank s).loss s v with
  | all _ t => exact t _ ⟨p,by omega⟩
#print axioms oddReturn
#print axioms Lift.under
end Upper
end
end Current.Wide.Arch

