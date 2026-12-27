import ArchQuayAccept
namespace Current.Wide.Arch
open Interval Watch
noncomputable section
variable {a c k n i j r h g m u t x y b : Nat} {P Q : Pos}
namespace Quay
open Profile CapeRead Relay
set_option maxHeartbeats 1500000
theorem Tips.p (s : Size a c k n) (h : Tips a c k n P) : P (2*a) ∧ P (2*a+1) ∧ P (3*a) ∧ P (3*a+1) := by
  have :=s.sum;have :=s.offset;have :=s.big
  exact ⟨(h.Drow _ (by omega) (by omega)).mpr (by omega),
    (h.Drow _ (by omega) (by omega)).mpr (by omega),
    (h.Qrow _ (by omega) (by omega)).mpr (by omega),
    (h.Qrow _ (by omega) (by omega)).mpr (by omega)⟩

theorem Tips.low (s : Size a c k n) (o : n%2=1) (h : Tips a c k n P) :
    Answer a c P (2*a+1) (a+2) := by
  have :=s.sum;have :=s.offset;have :=s.odd;have :=s.big;have :=s.wide
  obtain ⟨d,e,q,_⟩:=h.p s
  let Q:=cut a c P (2*a+1)
  have v : Q (2*a) := ⟨d, by unfold D;omega⟩
  have p : Q (3*a) := ⟨q, by unfold D;omega⟩
  have b (y) (l : 2*a+k+2≤y) (r : y<3*a) : Q y :=
    ⟨(h.Drow _ (by omega) r).mpr (by omega),by unfold D;omega⟩
  refine ⟨e,generator s (h.toReady.keep s (by omega)) (d:=false) ?_
    (top s o (b _ (by omega) (by omega))) ?_ (by rw [bit1 p];decide)⟩
  · intro y l _ _ g
    have w:y=2*a:=Nat.le_antisymm (Nat.le_of_not_gt fun u=>g _ (Nat.le_refl _) u v) l
    simp;omega
  refine ⟨by omega,by omega,?_,?_,?_⟩
  · rw [popfull (fun y i r=>b y (by omega) r)];simp;omega
  · change pop Q (2*a) (2*a+2)%2=true.toNat
    rw [popSingle (Nat.le_refl _) (by omega : 2*a<2*a+2) v
      (by intro y g l p;have m:y≠2*a+1:=fun i=>p.2 (.inl i.symm);omega)]
    rfl
  rw [pop0 (by intro y g l p;exact p.2 (by unfold D;omega))]
  rfl

theorem Tips.q (s : Size a c k n) (v : Portable a c k n) (h : Tips a c k n P) :
    Answer a c P (3*a+1) (3*a) := by
  have :=s.sum;have :=s.offset;have :=s.odd;have :=s.big
  obtain ⟨_,_,p,q⟩:=h.p s
  let Q:=duo a c P (3*a+1) (3*a)
  have b (y) (u : y<4*a) (e : y≠3*a+1) (g : y≠3*a) : Q y ↔ P y :=
    ⟨fun t=>t.1.1,fun t=>⟨⟨t,by unfold D;omega⟩,by unfold D;omega⟩⟩
  refine ⟨q,⟨p,by unfold D;omega⟩,HighRow.loss s v (P:=Q) (d:=false) ?_⟩
  refine ⟨(h.toReady.keep s (by omega)).keep s (by omega),?_,?_,?_,?_⟩
  · intro y t;have :=h.limit y t.1.1;exact Nat.lt_of_not_ge fun l=>t.2 (by unfold D;omega)
  · intro y l u;rw [b y (by omega) (by omega) (by omega),h.Drow _ l u]
  · intro y l u;unfold Q duo cut D;rw [h.Qrow _ l u];simp;omega
  rw [popEq (Q:=P) (fun y l u=>b y u (by omega) (by omega)),h.parity]

theorem tipsA (s : Size a c k n) (v : Portable a c k n) (h : Tips a c k n P) :
    Answer a c P (4*a) (4*a+1) := by
  have :=s.sum;have :=s.offset;have :=s.big
  have b : duo a c P (4*a) (4*a+1)=bare a P := by
    funext y;apply propext;constructor
    · intro q
      have :=h.limit y q.1.1
      have u:=q.1.2;have w:=q.2;unfold D at u w;exact ⟨q.1.1,by omega⟩
    rintro ⟨p,d⟩;exact ⟨⟨p,by unfold D;omega⟩,by unfold D;omega⟩
  exact ⟨h.za,⟨h.zb,by unfold D;omega⟩,by rw [b];exact (h.project s).loss s v⟩
#print axioms Tips.low
#print axioms Tips.q
#print axioms tipsA
end Quay
end
end Current.Wide.Arch

