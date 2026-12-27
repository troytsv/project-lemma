import ZeroPassTideBare
import ZeroPassShearGap
namespace Screen.DuoPass.FifthHigh.Tide
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast Screen.Coast.Narrow
noncomputable section
variable {a c k n m i j r x y z t b u v : Nat} {P Q W : Board}
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000

structure Shelf (a c k m : Nat) (P : Board) : Prop where
  f : Room a c (3*a) P
  q0 : P (3*a)
  q1 : P (3*a+1)
  mid : ∀ i,m<i → i≤k → P (3*a+i)
  no : ¬P (3*a+(k+m))
  one : P (3*a+(k+(m-1)))
  two : ¬P (3*a+(k+(m-2)))
  a0 : P (4*a)
  cap : ∀ y,P y → y≤4*a+m
  e : hs a P%2=0
  high : pop P (4*a+1) (4*a+m+1)%2=0

variable (s : Bounds a c k m) (p : Shelf a c k m P)
include s p

theorem Shelf.step (q : P x) (l : 3*a+1<x) (u : x≤4*a) (d : x≠4*a-2) :
    Answer a c P x (3*a+1) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  let R:=duo a c P x (3*a+1)
  refine ⟨q,⟨p.q1,by unfold D;omega⟩,exposed (P:=R) s (kept s.toSize p.f (by omega) (by omega))
    ⟨⟨p.q0,by unfold D;omega⟩,by unfold D;omega⟩ ?_ (fun h=>p.no h.1.1)
    ⟨⟨p.one,by unfold D;omega⟩,by unfold D;omega⟩ (fun h=>p.two h.1.1)
    (Narrow.two (by omega) u (by omega) (by omega) q p.q1 (by omega) p.e c) ?_⟩
  · intro y h;have :=p.cap y h.1.1;have :=h.2;unfold D at this;omega
  apply maxTwo (i:=x-3*a) (j:=x-3*a)
  intro t b w r;apply Classical.byContradiction;intro z
  exact r ⟨⟨p.mid t (by omega) (by omega),by unfold D;omega⟩,by unfold D;omega⟩

theorem Shelf.last : Answer a c P (4*a-2) (4*a) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  have q:P (4*a-2):=by rw [show 4*a-2=3*a+(k+(m-1)) by omega];exact p.one
  let R:=duo a c P (4*a-2) (4*a)
  have eq(t) (u:t≤4*a-3) : R t ↔ P t := by
    unfold R;rw [duo_eq];apply and_iff_left;unfold Gone D;omega
  refine ⟨q,⟨p.a0,by unfold D;omega⟩,xMatch (P:=R) s (kept s.toSize p.f (by omega) (by omega))
    ((eq _ (by omega)).mpr p.q0) ((eq _ (by omega)).mpr p.q1)
    (iff_of_false (fun t=>t.2 (.inl rfl)) (fun t=>p.no (by rw [←Nat.add_assoc];exact t.1.1)))
    (by intro y h;have :=p.cap y h.1.1;omega) ?_
    (Narrow.two (by omega) (by omega) (by omega) (by omega) q p.a0 (by omega) p.e c) ?_⟩
  · rw [popEq (Q:=P)]
    · exact p.high
    intro z b u;unfold R;rw [duo_eq];apply and_iff_left;unfold Gone D;omega
  apply maxTwo (i:=0) (j:=0)
  intro z l u t;exact False.elim (t ((eq _ (by omega)).mpr (p.mid z (by omega) (by omega))))

theorem Shelf.loss : Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  induction n : count P (5*a) using Nat.strongRecOn generalizing P with
  | ind i ih =>
    refine Interval.recursion.mpr ⟨id,?_⟩
    rintro ⟨x,q,z⟩
    by_cases b:x≤3*a
    · exact Narrow.allLow s p.f p.q0 p.q1 (p.mid _ (by omega) (by omega)) x b ⟨q,z⟩
    by_cases e:x≤4*a
    · by_cases t:x=4*a-2
      · subst x;exact (p.last s).reject ⟨q,z⟩
      by_cases t:x=3*a+1
      · subst x;exact ((p.step s p.a0 (by omega) (by omega) (by omega)).flip
          (by unfold D;omega)).reject ⟨q,z⟩
      exact (p.step s q (by omega) e (by omega)).reject ⟨q,z⟩
    have :=p.cap _ q
    obtain ⟨y,l,u,w,h⟩:=popOther (by omega:4*a+1≤x) (by omega:x<4*a+m+1) q p.high
    obtain ⟨eq,_,tot⟩:=Narrow.upperPair (a:=a) (x:=x) (y:=y) (by omega) (by omega) (by omega) (by omega) q w h.symm c
    have dec:=size_down (Q:=duo a c P x y) (fun _ p=>p.1.1) q
      (fun p=>p.1.2 (.inl rfl)) (5*a) (by omega)
    refine (Interval.recursion.mp z).2 ⟨y,⟨w,by unfold D;omega⟩,ih _ (n ▸ dec)
      (P:=duo a c P x y) ⟨kept s.toSize p.f (by omega) (by omega),
       (eq _ (by omega)).mpr p.q0,(eq _ (by omega)).mpr p.q1,
       fun j b d=>(eq _ (by omega)).mpr (p.mid j b d),fun h=>p.no h.1.1,
       (eq _ (by omega)).mpr p.one,fun h=>p.two h.1.1,(eq _ (by omega)).mpr p.a0,
       fun _ h=>p.cap _ h.1.1,?_,?_⟩ rfl⟩
    · unfold hs;rw [popEq (Q:=CrestPass.hole a P) (by intro j _ b;exact not_congr (eq _ (by omega)))]
      exact p.e
    have t:=tot (4*a+1) (4*a+m+1) (by omega) (by omega) l u (by omega)
    have :=p.high;omega

#print axioms Shelf.loss
end
end Screen.DuoPass.FifthHigh.Tide
