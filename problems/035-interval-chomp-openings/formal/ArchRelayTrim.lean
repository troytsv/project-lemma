import ArchRelayLong
namespace Current.Wide.Arch
open Interval Watch
noncomputable section
variable {a c k n i j r h g m u t x y b : Nat} {P Q : Pos}
namespace Relay
open Profile CapeRead
set_option maxHeartbeats 750000
variable {v : Nat}
theorem tipCount (s : Size a c k n) (w : v≤n+1)
    (p : ∀ i, 3*a≤i → i<4*a → (P i ↔ i<3*a+v)) :
    pop P (3*a) (4*a)=v := by
  have :=s.sum;have :=s.offset
  rw [Rim.popAdd P (by omega : 3*a≤3*a+v) (by omega : 3*a+v≤4*a),
    popfull (by intro i l g; exact (p _ l (by omega)).mpr g),
    pop0 (by intro i l g q;exact Nat.not_le.mpr ((p i (by omega) g).mp q) l)]
  omega

theorem trimmed (s : Size a c k n) (e : n<k) (h : Long a c k n t P)
    (l : 2*a+2≤x) (r : x<2*a+n+2)
    (g : 2*a+min t (x-2*a)≤y) (w : y≤2*a+n+2 ∨ y=2*a+k+n)
    (z) (a₁ : 3*a≤z) (a₂ : z<4*a) :
    duo a c P x y z ↔ z<3*a+min t (x-2*a) := by
  have :=s.sum;have :=s.offset;have :=s.odd;have :=s.big;have :=h.lo;have :=h.hi
  unfold duo cut D
  rw [h.strip _ a₁ a₂]
  omega

theorem withoutTip (s : Size a c k n) (e : n<k) (h : Long a c k n t P)
    (l : 2*a+2≤x) (r : x<2*a+n+2) (p : P x)
    (o : min t (x-2*a)%2=1) :
    Sill a c k n (duo a c P x (2*a+k+n)) := by
  have :=s.sum;have :=s.offset;have :=s.odd;have :=s.big;have :=h.lo;have :=h.hi
  have v:=trimmed s e h l r (y:=2*a+k+n) (by omega) (.inr rfl)
  refine ⟨(h.toReady.keep s (by omega)).keep s (by omega),?_,
    ⟨⟨h.toWindow.d0 s,by unfold D;omega⟩,by unfold D;omega⟩,
    ⟨⟨h.toWindow.d1 s,by unfold D;omega⟩,by unfold D;omega⟩,
    fun q=>q.2 (.inl rfl),fun i u w=>⟨⟨h.full _ (by omega) (by omega),by unfold D;omega⟩,
       by unfold D;omega⟩,(v _ (by omega) (by omega)).mpr (by omega),
    twoR s h.toWindow (by omega) (by omega) p (by omega) (by omega)
      (h.full _ (by omega) (by omega)) (by omega),?_⟩
  · intro z q;have b:=h.bound _ q.1.1
    apply Nat.le_of_not_gt;intro i
    have :=h.topAt s (by omega) q.1.1
    exact q.2 (by unfold D;omega)
  rw [tipCount s (by omega : min t (x-2*a)≤n+1) v,o]

theorem narrow (s : Size a c k n) (e : n<k) (h : Long a c k n t P)
    (l : 2*a+2≤x) (r : x<2*a+n+2) (p : P x)
    (g : 2*a+min t (x-2*a)≤y) (w : y≤2*a+n+2) (q : P y) (d : x≠y)
    (o : min t (x-2*a)%2=0) :
    Window a c k n (duo a c P x y) := by
  have :=s.sum;have :=s.offset;have :=s.odd;have :=s.big;have :=h.lo;have :=h.hi
  have v:=trimmed s e h l r g (.inl w)
  refine ⟨(h.toReady.keep s (by omega)).keep s (by omega),fun _ t=>h.bound _ t.1.1,
    fun z u j=>⟨⟨h.full _ u j,by unfold D;omega⟩,by unfold D;omega⟩,
    (v _ (by omega) (by omega)).mpr (by omega),
    (v _ (by omega) (by omega)).mpr (by omega),
    twoR s h.toWindow (by omega) (by omega) p (by omega) (by omega) q d,?_⟩
  rw [tipCount s (by omega : min t (x-2*a)≤n+1) v,o]

theorem topPair (s : Size a c k n) (e : n<k) (h : Long a c k n t P)
    (l : 2*a+2≤x) (r : x<2*a+n+2)
    (g : 2*a+min t (x-2*a)≤y) (w : y≤2*a+n+2) :
    span a k (duo a c P x y)=
      pop P (if y=2*a+n+2 then 4*a+2 else 4*a+1) (4*a+min t (x-2*a)) := by
  have :=s.sum;have :=s.offset;have :=s.odd;have :=s.big;have :=h.lo;have :=h.hi
  let d:=if y=2*a+n+2 then 4*a+2 else 4*a+1
  have u : 4*a+1≤d := by unfold d;split <;>omega
  let V : Pos:=fun z=>P z ∧ d≤z
  unfold span
  rw [popRestrict (P:=V) (t:=4*a+min t (x-2*a)) (by omega) (by
    intro z i j;unfold duo cut D V d;constructor
    · rintro ⟨⟨p,b⟩,a₀⟩
      have :=h.topAt s (by omega) p
      split <;>exact ⟨⟨p,by omega⟩,by omega⟩
    split <;>rintro ⟨⟨p,u⟩,m⟩ <;>exact ⟨⟨p,by omega⟩,by omega⟩)]
  exact popAbove u (fun _ _ _=>Iff.rfl)
#print axioms topPair
#print axioms withoutTip
end Relay
end
end Current.Wide.Arch

