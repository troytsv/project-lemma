import ArchUpperMiddle
namespace Current.Wide.Arch
open Interval Watch
noncomputable section
variable {a c k n i j r h g m u t x y b : Nat} {P Q : Pos}
namespace Upper
open Profile CapeRead Relay
set_option maxHeartbeats 1800000
theorem Lift.exit (s : Size a c k n) (g : Portable a c k n)
    (h : Lift a c k n j P) (l : 3*a<x) (r : x<3*a+j) :
    Answer a c P x (3*a) := by
  have :=s.sum;have :=s.offset;have :=s.big;have :=s.wide;have :=h.lo;have :=h.hi
  have u : P x:=(h.first _ (by omega) (by omega)).mpr r
  have v : P (3*a):=(h.first _ (by omega) (by omega)).mpr (by omega)
  let Q:=duo a c P x (3*a)
  have b (y) (u : y<4*a) (e : y≠x) (g : y≠3*a) : Q y ↔ P y :=
    ⟨fun t=>t.1.1,fun t=>⟨⟨t,by unfold D;omega⟩,by unfold D;omega⟩⟩
  refine ⟨u,⟨v,by unfold D;omega⟩,Mast.Plank.loss s g (P:=Q) (j:=j) ?_⟩
  refine ⟨(h.toReady.keep s (by omega)).keep s (by omega),h.lo,by omega,?_,?_,?_,?_,?_⟩
  · intro y e;have :=h.bound _ e.1.1
    exact Nat.lt_of_not_ge fun w=>e.2 (by unfold D;omega)
  · intro y d e;rw [b y (by omega) (by omega) (by omega),h.row _ d e]
  · intro t;exact False.elim (t.2 (.inl rfl))
  · have w:=popDrop (Q:=cut a c P x) (by omega : 3*a≤x) (by omega : x<3*a+k+1) u
      (by intro y d e;unfold cut D;apply and_congr_right;intro;omega)
    have t:=popDrop (Q:=Q) (P:=cut a c P x) (Nat.le_refl (3*a)) (by omega : 3*a<3*a+k+1)
      ⟨v,by unfold D;omega⟩ (by intro y d e;unfold Q duo cut D;apply and_congr_right;intro;omega)
    rw [popRestrict (t:=3*a+j) (P:=fun _=>True) (Q:=P) (by omega) (by
      intro y d e;rw [h.first _ d (by omega),true_and]),popfull (fun _ _ _=>trivial)] at w
    have :=h.even;change pop Q _ _ %2=0;omega
  rw [popEq (Q:=P) (l:=3*a+k+1) (r:=4*a) (fun y d e=>b y e (by omega) (by omega)),h.ends]

theorem dropPair {l r : Nat} (l₁ : l≤x) (r₁ : x<r) (p : P x)
    (l₂ : l≤y) (r₂ : y<r) (q : P y) (d : y≠x) (b : r≤l+a) (c : Nat) :
    pop (duo a c P x y) l r + 2=pop P l r := by
  have u:=popDrop (Q:=cut a c P x) l₁ r₁ p (by
    intro t a₁ a₂;unfold cut D; apply and_congr_right;intro;omega)
  have w:=popDrop (Q:=duo a c P x y) l₂ r₂ (P:=cut a c P x) ⟨q,by unfold D;omega⟩ (by
    intro t a₁ a₂;unfold duo cut D;apply and_congr_right;intro;omega)
  omega

def mass (a k j : Nat) (P : Pos) := pop P (3*a+k+1) (4*a)+pop P (4*a) (4*a+j)
theorem Lift.drop (s : Size a c k n) (h : Lift a c k n j P)
    (p : P x) (q : P y) (w : y≠x)
    (v : (3*a+k+1≤x ∧ x<4*a ∧ 3*a+k+1≤y ∧ y<4*a) ∨
      (4*a≤x ∧ x<4*a+j ∧ 4*a≤y ∧ y<4*a+j)) :
    Lift a c k n j (duo a c P x y) ∧ mass a k j (duo a c P x y)<mass a k j P := by
  have :=s.sum;have :=s.offset;have :=s.wide;have :=s.big;have :=h.hi
  let Q:=duo a c P x y
  have h₁:3*a+k+j<x := by
    by_cases u:x<3*a+k+j+1
    · have :=(h.first _ (by omega) u).mp p;omega
    omega
  have h₂:3*a+k+j<y := by
    by_cases u:y<3*a+k+j+1
    · have :=(h.first _ (by omega) u).mp q;omega
    omega
  have z (t) (f : t<4*a+j) (d : t≠x) (e : t≠y) : Q t ↔ P t :=
    ⟨fun u=>u.1.1,fun u=>⟨⟨u,by unfold D;omega⟩,by unfold D;omega⟩⟩
  have c₁:=h.ends;have c₂:=h.roof
  suffices u : (pop Q (3*a+k+1) (4*a)%2=0 ∧ pop Q (4*a) (4*a+j)%2=0 ∧ mass a k j Q<mass a k j P) from
    ⟨⟨(h.toReady.keep s (by omega)).keep s (by omega),h.lo,h.hi,h.even,
    fun t d=>h.bound _ d.1.1,
    fun t g l=>(z t (by omega) (by omega) (by omega)).trans (h.row t g l),
    fun t g l=>(z t (by omega) (by omega) (by omega)).trans (h.first t g l),u.1,u.2.1⟩,u.2.2⟩
  unfold mass
  rcases v with v|v
  · have t:=dropPair v.1 v.2.1 p v.2.2.1 v.2.2.2 q w (by omega : 4*a≤3*a+k+1+a) c
    have b:=popEq (P:=Q) (Q:=P) (l:=4*a) (r:=4*a+j) (fun t g l=>z t l (by omega) (by omega))
    dsimp only [Q] at b ⊢;omega
  have t:=dropPair v.1 v.2.1 p v.2.2.1 v.2.2.2 q w (by omega : 4*a+j≤4*a+a) c
  have b:=popEq (P:=Q) (Q:=P) (l:=3*a+k+1) (r:=4*a) (fun t g l=>z t (by omega) (by omega) (by omega))
  dsimp only [Q] at b ⊢;omega
#print axioms Lift.exit
#print axioms Lift.drop
end Upper
end
end Current.Wide.Arch

