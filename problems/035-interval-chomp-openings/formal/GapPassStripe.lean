import GapPassPair
import DuoPassYComplete
namespace Screen.Coast.GapPass
open Interval Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k n m r i j t x y z : Nat} {P R : Board}
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

open DuoPass DuoPass.Y

structure Stripe (a c k n : Nat) (P : Board) : Prop where
  f : Room a c (3*a) P
  q : ∀ j, j≤a → (P (3*a+j) ↔ j≠2)
  one : P (4*a+1)
  last : P (5*a)
  cap : ∀ z, P z → z≤4*a+1 ∨ (4*a+k+3≤z ∧ z<5*a) ∨ z=5*a
  rowY : ∀ j, 3≤j → j<n → j%2=1 → (P (4*a+k+j) ↔ P (4*a+k+j+1))

theorem stripeCount (s : Bounds a c k n) (l : 3≤i) (u : i≤n+1) (o : i%2=1)
    (pairs : ∀ j, 3≤j → j<i-1 → j%2=1 → (P (4*a+k+j) ↔ P (4*a+k+j+1))) :
    pop P (4*a+k+3) (4*a+k+i)%2=0 := by
  have :=s.l
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases g : i=3
    · rw [g,pop0 (by intros;omega)]
    obtain ⟨j,rfl⟩ : ∃ j, i=j+1+1 := ⟨i-2,by omega⟩
    have t:=ih j (by omega) (by omega) (by omega) (by omega)
      (fun z b v=>pairs z b (by omega))
    rw [←Nat.add_assoc,←Nat.add_assoc,CrestPass.grow _ (by omega),CrestPass.grow _ (by omega)]
    have h:=pairs j (by omega) (by omega) (by omega)
    by_cases p:P (4*a+k+j)
    · rw [bit1 p,bit1 (h.mp p)];omega
    rw [bit0 p,bit0 (mt h.mpr p)];omega

variable (s : Bounds a c k n) (b : Stripe a c k n P)
include s b

theorem Stripe.parity : pop P (4*a+k+3) (5*a)%2=0 := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  rw [show 5*a=4*a+k+(n+1) by omega]
  exact stripeCount s (by omega) (Nat.le_refl _) (by omega) (fun _ l u=>b.rowY _ l (by omega))

theorem Stripe.next (l : 3≤i) (u : i<n) (o : i%2=1) :
    Stripe a c k n (duo a c P (4*a+k+i) (4*a+k+i+1)) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  refine ⟨CrestPass.kept s.toSize b.f (by omega) (by omega),?_,
    ⟨⟨b.one,by unfold D;omega⟩,by unfold D;omega⟩,
    ⟨⟨b.last,by unfold D;omega⟩,by unfold D;omega⟩,fun _ q=>b.cap _ q.1.1,?_⟩
  · intro j h
    unfold duo cut D;rw [b.q j h];omega
  intro j l' u' o'
  have h:=b.rowY j l' u' o'
  unfold duo cut D;rw [h]
  by_cases p:P (4*a+k+j+1)
  · simp only [p,true_and];omega
  simp only [p,false_and]

theorem Stripe.center (l : 3≤i) (u : i<n) : Answer a c P (3*a+i) (3*a+n) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  let T:=duo a c P (3*a+i) (3*a+n)
  refine ⟨(b.q i (by omega)).mpr (by omega),⟨(b.q n (by omega)).mpr (by omega),by unfold D;omega⟩,
    stable (P:=T) s (v:=false) ⟨CrestPass.kept s.toSize b.f (by omega) (by omega),?_,?_,?_,?_,?_,by simp,?_,?_⟩⟩
  · exact ⟨⟨(b.q 0 (by omega)).mpr (by omega),by unfold D;omega⟩,by unfold D;omega⟩
  · exact ⟨⟨(b.q 1 (by omega)).mpr (by omega),by unfold D;omega⟩,by unfold D;omega⟩
  · exact fun q=>(b.q 2 (by omega)).mp q.1.1 rfl
  · exact fun q=>q.2 (.inl rfl)
  · intro j l r
    exact ⟨⟨(b.q j (by omega)).mpr (by omega),by unfold D;omega⟩,by unfold D;omega⟩
  · have h : pop (row a T) 3 n +1=pop (row a P) 3 n := by
      refine popDrop l u ((b.q i (by omega)).mpr (by omega)) ?_
      intro z v r
      unfold row T duo cut D;rw [b.q z (by omega)];omega
    rw [popfull (P:=row a P) (by intro j l u;exact (b.q j (by omega)).mpr (by omega))] at h
    change _=0;omega
  intro j
  simp only [Bool.false_eq_true,and_false,or_false]
  constructor
  · intro p
    have h:=b.cap _ p.1.1
    have d:=p.2;unfold D at d;omega
  intro v
  have p:P (4*a+j) := by
    rcases v with l|eq
    · have : j=0 ∨ j=1:=by omega
      rcases this with rfl|rfl
      · rw [show 4*a+0=3*a+a by omega];exact (b.q _ (Nat.le_refl _)).mpr (by omega)
      exact b.one
    rw [eq,show 4*a+a=5*a by omega];exact b.last
  exact ⟨⟨p,by unfold D;omega⟩,by unfold D;omega⟩

#print axioms Stripe.center
#print axioms Stripe.parity
#print axioms Stripe.next
end
end Screen.Coast.GapPass
