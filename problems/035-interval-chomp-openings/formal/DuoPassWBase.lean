import DuoPassWLive
import ZeroPassHBase
import ZeroPassClose2
namespace Screen.DuoPass.FifthHigh
open Interval Layers Current.Wide.Arch
noncomputable section
variable {a c r m i b j x y k u v : Nat} {P : Board}
set_option maxHeartbeats 1500000
open Current.Wide.Arch.CrestPass
open Screen.Coast
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
open Screen.Coast.Narrow
set_option maxRecDepth 5000
open Dawn
namespace Wing



open ZeroRead.Spur
variable {t L : Nat}

structure Block (a c k m L : Nat) (P : Board) : Prop where
  f : Room a c (3*a) P
  q : ∀ t, t≤k+3 → P (3*a+t)
  lo : 5≤L
  hi : L<m
  odd : L%2=1
  gap : ¬P (3*a+(k+L))
  run : ∀ t, L<t → t≤m → P (3*a+(k+t))
  one : P (4*a+1)
  top : ∀ x, P x → 4*a≤x → x=4*a+1 ∨ (4*a+3≤x ∧ x≠4*a+k+3 ∧ x<4*a+k+m)
  debt : hs a P%2=1
  left : pop P (4*a+3) (4*a+k+3)%2=0
  right : pop P (4*a+k+3) (5*a)%2=0

theorem Block.first (s : Bounds a c k m) (p : Block a c k m L P) :
    ¬goodAt a c off P (3*a+1) := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l
  rintro ⟨_,d⟩
  have f : Room a c (3*a) (cut a c P (3*a+1)):=⟨p.f.toReady.keep s.toSize (by omega),
    fun x l u=>⟨p.f.haveAt _ l u,by unfold D;omega⟩⟩
  exact (Interval.recursion.mp d).2 ⟨_,down s f ⟨p.q 0 (by omega),by unfold D;omega⟩
    (fun r=>r.2 (.inl rfl)) (iff_of_true ⟨p.q _ (by omega),by unfold D;omega⟩
       ⟨p.q _ (by omega),by unfold D;omega⟩)
    (fun j l u=>⟨p.q _ (by omega),by unfold D;omega⟩)
    ⟨p.run _ p.hi (by omega),by unfold D;omega⟩
    (by intro x q l;have :=p.top _ q.1 l;have :=q.2;unfold D at this;omega)⟩

theorem Block.pair (s : Bounds a c k m) (p : Block a c k m L P) (l : 2≤j) (u : j≤3) :
    Answer a c P (3*a+j) (4*a+1) := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l
  let R:=duo a c P (3*a+j) (4*a+1)
  have x:=p.q j (by omega)
  refine ⟨x,⟨p.one,by unfold D;omega⟩,pureY (P:=R) s (kept s.toSize p.f (by omega) (by omega))
    ⟨⟨p.q 0 (by omega),by unfold D;omega⟩,by unfold D;omega⟩
    ⟨⟨p.q _ (by omega),by unfold D;omega⟩,by unfold D;omega⟩
    (fun z l u=>⟨⟨p.q _ (by omega),by unfold D;omega⟩,by unfold D;omega⟩)
    ?_ ?_ ?_ ⟨j,l,by omega,fun q=>q.1.2 (.inl rfl)⟩⟩
  · change hs a R%2=0
    unfold R duo;rw [extra (by omega),dual s x (by omega) (by omega)]
    have :=p.debt;omega
  · intro y q t;have :=p.top _ q.1.1 (by omega);have :=q.2;have r:=q.1.2;unfold D at r this;omega
  rw [Rim.popAdd _ (j:=4*a+k+3) (by omega) (by omega),
    pop0 (by intro y l u q;exact q.1.2 (by unfold D;omega)),Nat.zero_add,
    popEq (Q:=P) (by intro y l u;unfold R;rw [duo_eq];apply and_iff_left_of_imp;intro q;
                     have :=p.top _ q (by omega);unfold Gone D;omega)]
  exact p.right

theorem Block.slim (s : Bounds a c k m) (p : Block a c k m L P) :
    ∃ Q, Station a c k m L Q ∧ ∀ x, Q x ↔ P x ∧ x<4*a+k+3 := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l
  let Q : Board := fun x=>P x ∧ x<4*a+k+3
  have f : Room a c (3*a) Q := by
    refine ⟨⟨⟨fun _ q=>p.f.ok.1 _ q.1,?_⟩,fun x l u=>⟨p.f.gen _ l u,by omega⟩⟩,
      fun x l u=>⟨p.f.haveAt _ l u,by omega⟩⟩
    intro y q x g h d
    have :=q.2
    exact ⟨p.f.ok.2 _ q.1 _ g h d,by omega⟩
  refine ⟨Q,⟨f,by have :=p.lo;omega,by have :=p.hi;omega,fun q=>p.gap q.1,
    fun t l u=>⟨p.run t l u,by omega⟩,fun t u=>⟨p.q _ (by omega),by omega⟩,
    iff_of_true ⟨p.one,by omega⟩ p.odd,?_,?_,?_⟩,fun _=>Iff.rfl⟩
  · intro y q t;have :=q.2;have :=p.top _ q.1 t;omega
  · unfold hs;rw [popEq (Q:=CrestPass.hole a P) (by
      intro t l u;unfold CrestPass.hole Q;rw [and_iff_left (by omega)]),p.odd];exact p.debt
  rw [Rim.popAdd _ (j:=4*a+k+3) (by omega) (by omega),
    pop0 (l:=4*a+k+3) (by intro y l u q;have :=q.2;omega),Nat.add_zero,
    popEq (Q:=P) (by intro y l u;exact and_iff_left u)]
  exact p.left

#print axioms Block.pair
#print axioms Block.first
#print axioms Block.slim
end Wing
end
end Screen.DuoPass.FifthHigh
