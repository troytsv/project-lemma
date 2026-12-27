import CrestPassNeutral
import CoastPassBare
import ZeroPassNorth
namespace Screen.DuoPass.FifthHigh
open Interval Layers Current.Wide.Arch
noncomputable section
variable {a c r m i b j x y k u v : Nat} {P : Board}
set_option maxHeartbeats 1500000
open Current.Wide.Arch.CrestPass
open Screen.Coast


structure Shelf (a c k m : Nat) (P : Board) : Prop where
  f : Room a c (3*a) P
  zero : P (3*a)
  first : ¬P (3*a+1)
  second : ¬P (3*a+2)
  mid : ∀ i, m<i → i≤k → P (3*a+i)
  cap : ∀ x, P x → 4*a≤x → 4*a+k<x ∧ x<5*a
  low : hs a P %2 = 0
  high : ys a k P %2 = 0

def flat (a : Nat) (P : Board) : Board := fun x=>P x ∧ x<4*a

theorem Shelf.flat (s : Bounds a c k m) (h : Shelf a c k m P) :
    Shelf a c k m (FifthHigh.flat a P) := by
  have :=s.offset;have :=s.sum;have :=s.l
  have r : Room a c (3*a) (FifthHigh.flat a P) := by
    refine ⟨⟨⟨fun _ p=>h.f.ok.1 _ p.1,?_⟩,fun x l u=>⟨h.f.gen x l u,by omega⟩⟩,
      fun x l u=>⟨h.f.haveAt x l u,by omega⟩⟩
    intro y p x g i d
    have :=p.2
    exact ⟨h.f.ok.2 _ p.1 _ g i d,by omega⟩
  refine ⟨r,⟨h.zero,by omega⟩,fun p=>h.first p.1,fun p=>h.second p.1,
    fun i l u=>⟨h.mid i l u,by omega⟩,fun x p l=>by have :=p.2;omega,?_,?_⟩
  · unfold hs
    rw [popEq (Q:=CrestPass.hole a P) (by
      intro t l v;unfold CrestPass.hole FifthHigh.flat;apply not_congr
      exact and_iff_left_of_imp fun q=>by have :=h.cap _ q;omega)]
    exact h.low
  unfold ys
  rw [pop0 (by intro x l u p;have :=p.2;omega)]

theorem Shelf.pair (s : Bounds a c k m) (h : Shelf a c k m P)
    (l : 4*a+k<x) (p : P x) (r : 4*a+k<y) (q : P y) (d : x≠y) :
    Shelf a c k m (duo a c P x y) := by
  have :=s.offset;have :=s.sum;have :=s.l
  have :=h.cap _ p (by omega);have :=h.cap _ q (by omega)
  refine ⟨kept s.toSize h.f (by omega) (by omega),
    ⟨⟨h.zero,by unfold D;omega⟩,by unfold D;omega⟩,fun p=>h.first p.1.1,fun p=>h.second p.1.1,
    fun i l u=>⟨⟨h.mid i l u,by unfold D;omega⟩,by unfold D;omega⟩,fun x p=>h.cap _ p.1.1,?_,?_⟩
  · rw [duo,extra (by omega),extra (by omega)];exact h.low
  have u:=h.high;unfold ys at u ⊢
  have :=dropTwo (a:=a) (c:=c) (l:=4*a+k+1) (b:=5*a) p q d (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  omega

theorem Shelf.loss {I : Board → Prop} (s : Bounds a c k m)
    (h : Shelf a c k m P) (g : I P)
    (sub : ∀ P Q : Board, I P → (∀ x, Q x → P x) → (∀ x, x<4*a → P x → Q x) → I Q)
    (floor : ∀ P, Shelf a c k m P → I P → (∀ x, P x → x<4*a) → Loss a c off P)
    (north : ∀ P, Shelf a c k m P → I P → ¬goodAt a c off P (3*a-1))
    (qmove : ∀ P, Shelf a c k m P → I P → ∀ i, 3≤i → i<a → ¬goodAt a c off P (3*a+i)) :
    Loss a c off P := by
  have :=s.offset;have :=s.sum;have :=s.l;have :=s.w
  induction n : count P (5*a) using Nat.strongRecOn generalizing P with
  | ind v ih =>
    refine Interval.recursion.mpr ⟨id,?_⟩
    rintro ⟨x,p,d⟩
    by_cases b : 4*a≤x
    · obtain ⟨r,t⟩:=h.cap _ p b
      obtain ⟨y,l,u,q,w⟩:=popOther (by omega : 4*a+k+1≤x) t p h.high
      have dec:=size_down (Q:=duo a c P x y) (fun _ p=>p.1.1) p
        (fun p=>p.1.2 (.inl rfl)) (5*a) t
      exact (Interval.recursion.mp d).2 ⟨_,⟨q,by unfold D;omega⟩,
        ih _ (n ▸ dec) (h.pair s r p (by omega) q w.symm)
          (sub _ _ g (fun _ p=>p.1.1) (fun _ u v=>⟨⟨v,by unfold D;omega⟩,by unfold D;omega⟩)) rfl⟩
    by_cases b : x=3*a
    · subst x
      refine (CoastPass.zero s.toSize s.e (b:=3*a+1) ⟨h.f.toReady,?_⟩ (by omega)).reject ⟨p,d⟩
      intro y l v;by_cases u : y<3*a
      · exact h.f.haveAt _ l u
      rw [show y=3*a by omega];exact h.zero
    by_cases b : 3*a<x
    · obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 3*a≤x)
      have r : i≠1:=by intro w;subst i;exact h.first p
      have t : i≠2:=by intro w;subst i;exact h.second p
      exact qmove _ h g i (by omega) (by omega) ⟨p,d⟩
    by_cases n : x=3*a-1
    · subst x;exact north _ h g ⟨p,d⟩
    by_cases v : 2*a+k+2≤x
    · obtain ⟨t,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 2*a≤x)
      rw [show t=k+(t-k) by omega] at p d
      exact (Narrow.Interior.low s h.f h.zero h.first (h.mid _ (by omega) (by omega))
        (by omega : 2≤t-k) (by omega)) ⟨p,d⟩
    have r := floor _ (h.flat s) (sub _ _ g (fun _ p=>p.1) (fun x l p=>⟨p,l⟩)) (fun _ p=>p.2)
    refine (Interval.recursion.mp r).2 ⟨x,⟨p,by omega⟩,?_⟩
    have eq : cut a c (FifthHigh.flat a P) x = cut a c P x := by
      funext y;apply propext;constructor
      · exact fun p=>⟨p.1.1,p.2⟩
      refine fun q=>⟨⟨q.1,?_⟩,q.2⟩
      have :=h.cap _ q.1;have z:=q.2;unfold D at z;omega
    rwa [eq]

#print axioms Shelf.loss

end
end Screen.DuoPass.FifthHigh
