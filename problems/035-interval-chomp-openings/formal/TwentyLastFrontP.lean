import TwentyGXBase
namespace Twenty
open _root_.EvenH
-- LastFrontMarks
namespace EvenG.LastFront
open Interval Layers EvenH
noncomputable section
variable {a c m i j h t : Nat} {P : Board}

structure Edge (a c m : Nat) : Prop where
  small : 5≤m
  eq : a=4*m
  cm : c=m+1
  odd : m%2=1

theorem Edge.field (e : Edge a c m) : F a c (a-m) (2*m) m (2*m-2) := by
  obtain ⟨_,_,_,_⟩ := e
  have g := EvenH.field (a:=a) (c:=c) (by omega) (by omega) (by omega) (by omega)
  rw [show a+1-c=a-m by omega, show a+2-2*c=2*m by omega, show c-1=m by omega,
    show a-2*c=2*m-2 by omega] at g
  exact g

theorem physical (e : Edge a c m) :
    Local a c off (Physical.Board a c) (8*a-2*c+(2*a+2*m))
      (coast a (2*m) m) (wake a (2*m) m) := fromD e.field

structure Hole (a m h : Nat) (P : Board) : Prop where
  bound : h<m-2
  low : ∀ i,i<h → P i
  miss : ¬P h
  pin : P (a-1)
  last : ∀ j,h≤j → j<m-1 → ¬P (a+j)

theorem Hole.test (b : Hole a m h P) :
    wake a (2*m) m P ↔ Wn a P 0 h%2=0 := by
  have := b.bound
  simp only [wake,shallow,J,bit1 b.pin]
  constructor
  · rintro ⟨t,_,u,z,v⟩
    by_cases l : t≤h
    · unfold lead at z
      rw [popfull (fun i _ y=>b.low i (by omega))] at z
      omega
    unfold Wn at *
    rw [Gap.add _ (j:=a+h) (by omega) (by omega),pop0 (l:=a+h) (r:=a+t)
      (fun z l u p=>b.last (z-a) (by omega) (by omega) (by rwa [show a+(z-a)=z by omega]))] at v
    omega
  intro o
  refine ⟨h+1,by omega,by omega,?_,?_⟩
  · unfold lead
    rw [show min (h+1) (m-2)=h+1 by omega,pop,ite_eq_left (Nat.zero_le h),
      bit0 b.miss,popfull (fun i _ y=>b.low i y)]
    omega
  unfold Wn at *
  rw [show a+(h+1)=a+h+1 by omega,pop,ite_eq_left (show a+0≤a+h by omega),
    bit0 (b.last h (by omega) (by omega))]
  omega

theorem firstHole (e : Edge a c m) (low : ∀ i,i<m-2 → P i)
    (pin : P (a-1)) (u : i<m-2) : Hole a m i (cut a c P i) := by
  have := e.eq; have := e.cm
  exact ⟨u,fun j _=>⟨low j (by omega),by unfold D; omega⟩,
    fun p=>p.2 (.inl rfl),⟨pin,by unfold D; omega⟩,fun j _ _ p=>p.2 (by unfold D; omega)⟩

theorem first (e : Edge a c m) (low : ∀ i,i<m-2 → P i)
    (pin : P (a-1)) (u : i<m-2) :
    wake a (2*m) m (cut a c P i) ↔ Wn a P 0 i%2=0 := by
  have := e.eq
  rw [(firstHole e low pin u).test,Wn,Wn,
    show pop (cut a c P i) (a+0) (a+i)=pop P (a+0) (a+i) from
      popEq (fun j _ _=>and_iff_left (by unfold D; omega))]

theorem Hole.child (e : Edge a c m) (b : Hole a m h P) (u : i<m-2) :
    Hole a m (min i h) (cut a c P i) := by
  have := e.eq; have := e.cm; have := b.bound
  refine ⟨by omega,fun j _=>⟨b.low j (by omega),by unfold D; omega⟩,?_,
    ⟨b.pin,by unfold D; omega⟩,?_⟩
  · intro p
    by_cases t : i≤h
    · exact p.2 (by unfold D; omega)
    exact b.miss (by rw [show h=min i h by omega]; exact p.1)
  intro j l w p
  by_cases t : h≤j
  · exact b.last j t w p.1
  exact p.2 (by unfold D; omega)

theorem second (e : Edge a c m) (b : Hole a m h P) (u : i<m-2) :
    wake a (2*m) m (cut a c P i) ↔ Wn a P 0 (min i h)%2=0 := by
  have := e.eq
  rw [(Hole.child e b u).test,Wn,Wn,
    show pop (cut a c P i) (a+0) (a+min i h)=pop P (a+0) (a+min i h) from
      popEq (fun j _ _=>and_iff_left (by unfold D; omega))]

theorem takeW (e : Edge a c m) (b : Hole a m h P) (u : j<h) (p : P (a+j)) :
    wake a (2*m) m (cut a c P (a+j)) ↔ Wn a P 0 h%2=1 := by
  have := e.eq; have := b.bound
  have v : Hole a m h (cut a c P (a+j)) :=
    ⟨b.bound,fun i w=>⟨b.low i w,by unfold D; omega⟩,fun r=>b.miss r.1,
      ⟨b.pin,by unfold D; omega⟩,fun t l w r=>b.last t l w r.1⟩
  rw [v.test,Wn,Wn]
  have := popDrop (l:=a+0) (r:=a+h) (Q:=cut a c P (a+j)) (by omega) (by omega) p
    (fun i _ _=>and_congr_right fun _=>by unfold D; omega)
  omega

def lone (a m : Nat) (P : Board) : Prop := P a ∧ ∀ j, 1≤j → j<m-1 → ¬P (a+j)

theorem full (low : ∀ i,i<m-2 → P i) (pin : P (a-1)) : ¬wake a (2*m) m P := by
  simp only [wake,shallow,J,bit1 pin]
  rintro ⟨t,_,u,b,_⟩
  rw [leadFull low u] at b
  omega

theorem takeJ (e : Edge a c m) (low : ∀ i,i<m-2 → P i) :
    ¬wake a (2*m) m (cut a c P (a-1)) ↔ lone a m P := by
  have := e.eq; have := e.small
  have t : ∀ i,i<m-2 → cut a c P (a-1) i := fun i u=>⟨low i u,by unfold D; omega⟩
  have off : ¬ cut a c P (a-1) (a-1) := fun p=>p.2 (.inl rfl)
  have w : ∀ z,1≤z → z<m →
      (shallow a m (cut a c P (a-1)) z ↔ pop P a (a+z)%2=0) := by
    intro z l u
    rw [shallow,J,bit0 off,leadFull t u,Wn,
      show pop (cut a c P (a-1)) (a+0) (a+z)=pop P a (a+z) from
      popEq (fun j _ _=>and_iff_left (by unfold D; omega))]
    omega
  simp only [wake]
  constructor
  · intro r
    have o : ∀ z,1≤z → z<m → pop P a (a+z)%2=1 := by
      intro z l u
      have n : ¬pop P a (a+z)%2=0 := fun b=>r ⟨z,l,u,(w z l u).mpr b⟩
      omega
    constructor
    · apply Classical.byContradiction
      intro p
      have f := o 1 (by omega) (by omega)
      rw [pop0 (fun j l u=>by rw [show j=a by omega];exact p)] at f
      omega
    intro j l u p
    have f := o (j+1) (by omega) (by omega)
    rw [show a+(j+1)=a+j+1 by omega,pop,ite_eq_left (show a≤a+j by omega),bit1 p] at f
    have := o j l (by omega)
    omega
  rintro ⟨p,v⟩ ⟨z,l,u,b⟩
  have f := (w z l u).mp b
  rw [Gap.add _ (j:=a+1) (by omega) (by omega),
    popfull (fun i l u=>by rw [show i=a by omega];exact p),
    pop0 (fun i l u=>by rw [show i=a+(i-a) by omega];exact v _ (by omega) (by omega))] at f
  omega

#print axioms physical
#print axioms full
#print axioms takeJ
#print axioms first
#print axioms second
#print axioms takeW
end
end EvenG.LastFront

-- LastCutSpec
namespace EvenG.LastFront
open Interval Layers EvenH
noncomputable section
variable {a c m i j h t b r l u v w p x y z : Nat} {P Q : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 4000


def RLaw (a c m : Nat) : Prop :=
  ∀ {P : Board} (r : Nat), r<4 → Current a c (2*m) m P →
    (∀ z,z<m-2 → P z) → (∀ z,2*m-2≤z → z<2*m+2 → P z) → P (a-1) → (P a ∨ P (a+1)) →
    (goodAt a c (wake a (2*m) m) P (2*m-2+r) ↔
      pop P a (6*m-2+r)%2=1 ∧ pop P (9*m-2+r) (10*m-2+r)%2=0)

namespace LastCut
def PTest (a c m : Nat) : Prop :=
  ∀ {P : Board} {i : Nat}, Current a c (2*m) m P → (∀ z,z<m-2 → P z) → P (a-1) → i<m-2 →
    (goodAt a c (wake a (2*m) m) P i ↔ Wn a P 0 i%2=1 ∧
      pop P (2*a-m+i) (2*a+i)%2=0 ∧ ∃ j,j<i ∧ P (a+j) ∧ (∀ z,z<j → ¬P (a+z)) ∧
       (pop P (2*m-2) (2*m+2)+(m-4-j)+(if j=0 then 1 else 0))%2=0)
end LastCut
end
end EvenG.LastFront

-- LastFrontPocket
namespace EvenG.LastFront
open Interval Layers EvenH
noncomputable section
variable {a c m i j h t x z : Nat} {P : Board}

structure Pocket (a c m i j h : Nat) (P : Board) : Prop where
  board : Current a c (2*m) m P
  bound : i<m-2
  le : h≤i
  lt : j<h
  low : ∀ t,t<h → P t
  miss : ¬P h
  hit : P (a+j)
  beforeW : ∀ t,t<j → ¬P (a+t)
  cap : ∀ x,P x → x<a+h ∨ 2*a-m+i≤x ∧ x<2*a+i
  quiet : ¬wake a (2*m) m P

theorem lone.silent (q : lone a m P) : ¬wake a (2*m) m P := by
  simp only [wake,shallow,Wn]
  rintro ⟨z,l,u,_,b⟩
  rw [popSingle (x:=a) (by omega) (by omega) q.1 (by
    intro i l u h
    by_cases d : i=a
    · exact d
    exact False.elim (q.2 (i-a) (by omega) (by omega) (by rwa [show a+(i-a)=i by omega])))] at b
  omega

theorem shortLone (l : 0<h) (u : h<m-2) (low : ∀ t,t<h → P t)
    (last : ∀ t,h≤t → t<m-1 → ¬P (a+t)) (no : ¬P (a-1))
    (q : ¬wake a (2*m) m P) : lone a m P := by
  have o : ∀ t, 1≤t → t≤h → pop P a (a+t)%2=1 := by
    intro t f g
    have b : ¬pop P a (a+t)%2=0 := by
      intro b
      apply q
      refine ⟨t,f,by omega,?_⟩
      simp only [shallow,lead,J,bit0 no,Wn]
      rw [popfull (fun j _ k=>low j (by omega))]
      exact ⟨by omega,b⟩
    omega
  constructor
  · apply Classical.byContradiction
    intro p
    have f := o 1 (by omega) (by omega)
    rw [pop0 (fun j l u=>by rw [show j=a by omega];exact p)] at f
    omega
  intro j v w p
  by_cases g : h≤j
  · exact last j g w p
  have f := o (j+1) (by omega) (by omega)
  rw [show a+(j+1)=a+j+1 by omega,pop,ite_eq_left (show a≤a+j by omega),bit1 p] at f
  have := o j v (by omega)
  omega

namespace Pocket
variable (e : Edge a c m) (b : Pocket a c m i j h P)
include e b

theorem last : ∀ t,h≤t → t<m-1 → ¬P (a+t) := by
  have := e.eq
  intro t _ _ p
  have := b.cap _ p
  omega

theorem hole (pin : P (a-1)) : Hole a m h P :=
  ⟨Nat.lt_of_le_of_lt b.le b.bound,b.low,b.miss,pin,b.last e⟩

theorem odd (pin : P (a-1)) : Wn a P 0 h%2=1 := by
  have n := mt (b.hole e pin).test.mpr b.quiet
  omega

theorem absent (pin : ¬P (a-1)) : j=0 ∧ lone a m P := by
  have := b.lt; have := b.le; have := b.bound
  have l := shortLone (by omega) (h:=h) (by omega) b.low (b.last e) pin b.quiet
  refine ⟨?_,l⟩
  by_cases f : j=0
  · exact f
  exact False.elim (b.beforeW 0 (by omega) l.1)

theorem dropZero (pin : ¬P (a-1)) : wake a (2*m) m (cut a c P 0) := by
  have := b.le; have := b.lt; have := b.bound; have := e.eq; have := e.cm
  have nc : ¬cut a c P 0 h := fun t=>b.miss t.1
  have live : pop (cut a c P 0) 0 h + 1 = pop P 0 h :=
    popDrop (x:=0) (by omega) (by omega) (b.low _ (by omega))
      (fun i _ _=>and_congr_right fun _=>by unfold D;omega)
  rw [popfull (fun t _ l=>b.low t l)] at live
  refine ⟨h+1,by omega,by omega,?_⟩
  simp only [shallow,lead,J,bit0 (show ¬cut a c P 0 (a-1) from fun t=>pin t.1),Wn]
  rw [show min (h+1) (m-2)=h+1 by omega,pop,ite_eq_left (Nat.zero_le h),bit0 nc,
    pop0 (l:=a+0) (r:=a+(h+1)) (fun z _ _ w=>w.2 (by unfold D; omega))]
  exact ⟨by omega,rfl⟩

theorem above (u : x<m-2) (safe : ¬wake a (2*m) m (cut a c P x)) : j<x := by
  by_cases pin : P (a-1)
  · by_cases k : j<x
    · exact k
    apply False.elim
    apply safe
    rw [second e (b.hole e pin) u,Wn,pop0]
    intro t l r p
    exact b.beforeW (t-a) (by omega) (by rwa [show a+(t-a)=t by omega])
  have := (b.absent e pin).1
  have n : x≠0 := fun v=>safe (v.symm ▸ b.dropZero e pin)
  omega

theorem banW (l : a≤x) (u : x<a+h) (p : P x) : wake a (2*m) m (cut a c P x) := by
  have := b.lt; have := b.le; have := b.bound; have := e.eq
  by_cases pin : P (a-1)
  · rw [show x=a+(x-a) by omega]
    exact (takeW e (b.hole e pin) (j:=x-a) (by omega)
      (by rwa [show a+(x-a)=x by omega])).mpr (b.odd e pin)
  have d := (b.absent e pin).2
  have r : x=a := by
    by_cases f : x=a
    · exact f
    exact False.elim (d.2 (x-a) (by omega) (by omega) (by rwa [show a+(x-a)=x by omega]))
  subst x
  apply Classical.byContradiction
  intro n
  have w := shortLone (a:=a) (m:=m) (h:=h) (P:=cut a c P a) (by omega) (by omega)
    (fun t l=>⟨b.low t l,by unfold D;omega⟩)
    (fun t l u g=>b.last e t l u g.1) (fun g=>pin g.1) n
  exact w.1.2 (.inl rfl)

theorem banJ (safe : ¬wake a (2*m) m (cut a c P (a-1))) : j=0 := by
  have := b.lt; have := b.le; have := b.bound; have := e.eq
  have w := shortLone (a:=a) (m:=m) (h:=h) (P:=cut a c P (a-1)) (by omega) (by omega)
    (fun t l=>⟨b.low t l,by unfold D;omega⟩)
    (fun t l u g=>b.last e t l u g.1) (fun g=>g.2 (.inl rfl)) safe
  by_cases k : j=0
  · exact k
  exact False.elim (b.beforeW 0 (by omega) w.1.1)
end Pocket
end
end EvenG.LastFront

-- LastFrontStep
namespace EvenG.LastFront
open Interval Layers EvenH
noncomputable section
variable {a c m i j h t x z : Nat} {P : Board}

def bulk (a m j : Nat) (P : Board) :=
  pop P (j+1) (m-2) + pop P (2*m-2) (2*m+2) + (if j=0 then J a P else 0)
def tips (a m i : Nat) (P : Board) := pop P (2*a-m+i) (2*a+i)
def small (a m j x : Nat) := (j<x ∧ x<m-2) ∨
  (2*m-2≤x ∧ x<2*m+2) ∨ (x=a-1 ∧ j=0)
def high (a m i x : Nat) := 2*a-m+i≤x ∧ x<2*a+i

namespace Pocket
variable (e : Edge a c m) (b : Pocket a c m i j h P)
include e b

theorem safeMove (p : P x) (q : ¬wake a (2*m) m (cut a c P x)) :
    small a m j x ∨ high a m i x := by
  have := e.eq; have := b.lt; have := b.le; have := b.bound
  have f := b.board.1 _ p
  unfold coast at f
  rcases b.cap _ p with u|u
  · by_cases l : x<m-2
    · exact .inl (.inl ⟨b.above e l q,l⟩)
    by_cases k : 2*m-2≤x ∧ x<2*m+2
    · exact .inl (.inr (.inl k))
    by_cases v : a≤x
    · exact False.elim (q (b.banW e v u p))
    have t : x=a-1 := by omega
    subst x
    exact .inl (.inr (.inr ⟨rfl,b.banJ e q⟩))
  exact .inr u

theorem step (p : P x) (q : ¬wake a (2*m) m (cut a c P x)) :
    Pocket a c m i j (min x h) (cut a c P x) := by
  have v := b.safeMove e p q
  unfold small high at v
  have := e.eq; have := e.cm; have := e.small
  have := b.lt; have := b.le; have := b.bound
  refine ⟨b.board.cutAt (by omega),b.bound,by omega,by omega,
    fun t _=>⟨b.low t (by omega),by unfold D; omega⟩,?_,
    ⟨b.hit,by unfold D; omega⟩,fun t l y=>b.beforeW t l y.1,?_,q⟩
  · intro y
    by_cases u : x≤h
    · exact y.2 (.inl (by omega))
    apply b.miss
    rw [show h=min x h by omega]
    exact y.1
  intro z w
  rcases b.cap _ w.1 with l|l
  · left
    have := w.2; unfold D at this
    omega
  exact .inr l

theorem upper (v : (2*m-2≤x ∧ x<2*m+2) ∨ high a m i x) :
    ¬wake a (2*m) m (cut a c P x) := by
  unfold high at v
  have := e.eq; have := e.small
  intro w
  apply b.quiet
  obtain ⟨t,l,u,r⟩ := w
  refine ⟨t,l,u,?_⟩
  have eq (z) (d : z<m-2 ∨ a-1≤z ∧ z<a+m-1) : cut a c P x z ↔ P z :=
    and_iff_left (by unfold D;omega)
  rw [ite_eq_left rfl] at r
  rw [ite_eq_left rfl,shallow,lead,J,Wn,
    show bit P (a-1)=bit (cut a c P x) (a-1) by
      unfold bit; rw [propext (eq _ (by omega))],
    show pop P 0 (min t (m-2)) = pop (cut a c P x) 0 (min t (m-2)) from
      popEq (fun z _ _=>(eq z (by omega)).symm),
    show pop P (a+0) (a+t)=pop (cut a c P x) (a+0) (a+t) from
      popEq (fun z _ _=>(eq z (by omega)).symm)]
  exact r

theorem empty (l : 2*m-2≤x) (u : x<2*m+2) :
    tips a m i (cut a c P x)=0 := by
  have := e.eq; have := e.cm; have := e.small; have := b.bound
  exact pop0 (fun y _ _ w=>w.2 (by unfold D; omega))

theorem fullR (t : tips a m i P≠0) (l : 2*m-2≤x) (u : x<2*m+2) : P x := by
  have := e.eq; have := e.cm; have := e.small; have := b.bound
  obtain ⟨z,y,w,p⟩ := popPoint t
  exact b.board.2.2 z p x (.inr ⟨l,.inr (.inl u)⟩) (by unfold D; omega)
end Pocket
end
end EvenG.LastFront

-- LastFrontCount
namespace EvenG.LastFront
open Interval Layers EvenH
noncomputable section
variable {a c m i j h t x z : Nat} {P : Board}

theorem lowCount {l r : Nat} (u : r≤a) (p : P x) :
    pop (cut a c P x) l r + (if l≤x ∧ x<r then 1 else 0)=pop P l r := by
  split
  · rename_i h
    exact popDrop h.1 h.2 p (fun z _ _=>and_congr_right fun _=>by unfold D;omega)
  rw [Nat.add_zero]
  exact popEq (fun z _ _=>and_iff_left (by unfold D; omega))

theorem smallCount (e : Edge a c m) (v : small a m j x) (p : P x) :
    bulk a m j (cut a c P x)+1=bulk a m j P := by
  have := e.eq; have := e.small
  have l := lowCount (a:=a) (c:=c) (l:=j+1) (r:=m-2) (by omega) p
  have r := lowCount (a:=a) (c:=c) (l:=2*m-2) (r:=2*m+2) (by omega) p
  have k : J a (cut a c P x)+(if x=a-1 then 1 else 0)=J a P := by
    unfold J
    split
    · subst x
      rw [bit1 p,bit0 (show ¬cut a c P (a-1) (a-1) from fun q=>q.2 (.inl rfl))]
    unfold bit
    rw [propext (show cut a c P x (a-1) ↔ P (a-1) from and_iff_left (by unfold D;omega))]
    rfl
  unfold small at v
  unfold bulk
  split at l <;> split at r <;> split at k <;> split <;> omega

theorem highCount (e : Edge a c m) (v : high a m i x) (p : P x) :
    bulk a m j (cut a c P x)=bulk a m j P ∧ tips a m i (cut a c P x)+1=tips a m i P := by
  have := e.eq; have := e.small
  unfold high at v
  refine ⟨?_,popDrop v.1 v.2 p (fun z _ _=>and_congr_right fun _=>by unfold D;omega)⟩
  unfold bulk J
  rw [show bit (cut a c P x) (a-1)=bit P (a-1) by
      unfold bit; rw [propext (show cut a c P x (a-1) ↔ P (a-1) from before (by omega))],
    show pop (cut a c P x) (j+1) (m-2) = pop P (j+1) (m-2) from
      popEq (fun _ _ _=>before (by omega)),
    show pop (cut a c P x) (2*m-2) (2*m+2) = pop P (2*m-2) (2*m+2) from
      popEq (fun _ _ _=>before (by omega))]

theorem tipEmpty (n : tips a m i P=0) : tips a m i (cut a c P x)=0 := by
  by_cases z : tips a m i (cut a c P x)=0
  · exact z
  obtain ⟨y,l,u,p⟩ := popPoint z
  have := monoPop (l:=2*a-m+i) P (show y+1≤2*a+i by omega)
  rw [pop,ite_eq_left l,bit1 p.1] at this
  unfold tips at n
  omega

namespace Pocket
variable (e : Edge a c m) (b : Pocket a c m i j h P)
include e b
theorem lowQuiet (u : x<m-2) (d : j<x) (v : h≤x ∨ x=j+1) :
    ¬wake a (2*m) m (cut a c P x) := by
  have := b.lt; have := b.le; have := b.bound; have := e.eq
  by_cases g : P (a-1)
  · rw [second e (b.hole e g) u]
    rcases v with v|v
    · rw [show min x h=h by omega]; have := b.odd e g; omega
    rw [show min x h=j+1 by omega,Wn,
      popSingle (x:=a+j) (by omega) (by omega) b.hit]
    · omega
    intro z l u p
    by_cases k : z=a+j
    · exact k
    exact False.elim (b.beforeW (z-a) (by omega) (by rwa [show a+(z-a)=z by omega]))
  obtain ⟨_,r⟩ := b.absent e g
  exact lone.silent ⟨⟨r.1,by unfold D;omega⟩,fun t l v p=>r.2 t l v p.1⟩

theorem finalQuiet (z : j=0) (u : h=1) : ¬wake a (2*m) m (cut a c P (a-1)) := by
  have := e.eq; have := e.small
  subst j; subst h
  exact lone.silent ⟨⟨b.hit,by unfold D;omega⟩,fun t l v p=>b.last e t l v p.1⟩
end Pocket
end
end EvenG.LastFront

-- LastFrontValue
namespace EvenG.LastFront
open Interval Layers EvenH
noncomputable section
variable {a c m i j h t x z : Nat} {P : Board}

namespace Pocket
variable (e : Edge a c m) (b : Pocket a c m i j h P)
include e b

theorem chooseSmall (v : bulk a m j P≠0) :
    ∃ x,P x ∧ small a m j x ∧ ¬wake a (2*m) m (cut a c P x) ∧ tips a m i (cut a c P x)=0 := by
  have := b.le; have := b.lt; have := b.bound; have := e.small
  by_cases d : tips a m i P=0
  · by_cases r : pop P (2*m-2) (2*m+2)≠0
    · obtain ⟨z,l,u,p⟩ := popPoint r
      exact ⟨z,p,.inr (.inl ⟨l,u⟩),b.upper e (.inl ⟨l,u⟩),b.empty e l u⟩
    by_cases t : j+1<h
    · exact ⟨j+1,b.low _ t,.inl ⟨by omega,by omega⟩,
        b.lowQuiet e (by omega) (by omega) (.inr rfl),tipEmpty d⟩
    by_cases y : pop P (j+1) (m-2)≠0
    · obtain ⟨z,l,u,p⟩ := popPoint y
      exact ⟨z,p,.inl ⟨l,u⟩,b.lowQuiet e u l (.inl (by omega)),tipEmpty d⟩
    unfold bulk J at v
    have z : j=0 := by split at v <;> omega
    have p : P (a-1) := by
      apply Classical.byContradiction
      intro no; rw [bit0 no] at v; split at v <;> omega
    exact ⟨a-1,p,.inr (.inr ⟨rfl,z⟩),b.finalQuiet e z (by omega),tipEmpty d⟩
  exact ⟨2*m-2,b.fullR e d (by omega) (by omega),.inr (.inl ⟨by omega,by omega⟩),
    b.upper e (.inl ⟨by omega,by omega⟩),b.empty e (by omega) (by omega)⟩

theorem value : Loss a c (wake a (2*m) m) P ↔
    bulk a m j P%2=0 ∧ tips a m i P%2=0 := by
  induction u : bulk a m j P + tips a m i P using Nat.strongRecOn generalizing h P with
  | ind n ih =>
    rw [recursion,and_iff_right b.quiet]
    constructor
    · intro no
      have low : bulk a m j P%2=0 := by
        by_cases z : bulk a m j P%2=0
        · exact z
        obtain ⟨x,p,s,q,t⟩ := b.chooseSmall e (by omega)
        have := smallCount (c:=c) e s p
        apply False.elim
        apply no
        refine ⟨x,p,?_⟩
        exact (ih (bulk a m j (cut a c P x) + tips a m i (cut a c P x)) (by omega)
          (b.step e p q) rfl).mpr ⟨by omega,by omega⟩
      refine ⟨low,?_⟩
      by_cases z : tips a m i P%2=0
      · exact z
      obtain ⟨x,l,r,p⟩ := popPoint (show tips a m i P≠0 by omega)
      have v : high a m i x := ⟨l,r⟩
      obtain ⟨_,_⟩ := highCount (j:=j) e v p
      apply False.elim
      apply no
      refine ⟨x,p,?_⟩
      exact (ih (bulk a m j (cut a c P x) + tips a m i (cut a c P x)) (by omega)
        (b.step e p (b.upper e (.inr v))) rfl).mpr ⟨by omega,by omega⟩
    rintro ⟨l,r⟩ ⟨x,p,k⟩
    have q := (recursion.mp k).1
    have v := b.step e p q
    rcases b.safeMove e p q with y|y
    · have := smallCount e y p
      have z : tips a m i (cut a c P x) ≤ tips a m i P := by
        unfold tips
        generalize hr : 2*a+i = t
        clear hr
        induction t with
        | zero => exact Nat.le_refl _
        | succ t ht =>
          rw [pop,pop]
          have d : bit (cut a c P x) t ≤ bit P t := by
            unfold bit; split
            · rename_i g; rw [ite_eq_left g.1];exact Nat.le_refl _
            omega
          split <;> omega
      have := (ih (bulk a m j (cut a c P x)+tips a m i (cut a c P x)) (by omega)
        v rfl).mp k
      omega
    obtain ⟨_,_⟩ := highCount (j:=j) e y p
    have := (ih (bulk a m j (cut a c P x)+tips a m i (cut a c P x)) (by omega)
      v rfl).mp k
    omega
end Pocket
#print axioms Pocket.value
end
end EvenG.LastFront

-- LastFrontP
namespace EvenG.LastFront
open Interval Layers EvenH
noncomputable section
variable {a c m i j h t x z : Nat} {P : Board}

theorem initial (e : Edge a c m) (f : Current a c (2*m) m P) (low : ∀ z,z<m-2 → P z)
    (u : i<m-2) (l : j<i) (v : P (a+j)) (d : ∀ z,z<j → ¬P (a+z))
    (q : ¬wake a (2*m) m (cut a c P i)) :
    Pocket a c m i j i (cut a c P i) := by
  have := e.eq; have := e.cm
  refine ⟨f.cutAt (by omega),u,by omega,l,fun t h=>⟨low _ (by omega),by unfold D;omega⟩,
    fun p=>p.2 (.inl rfl),⟨v,by unfold D;omega⟩,fun t h b=>d _ h b.1,?_,q⟩
  intro x w
  have := w.2
  unfold D at this
  omega

theorem opening (e : Edge a c m) (f : Current a c (2*m) m P) (low : ∀ z,z<m-2 → P z)
    (u : i<m-2) (l : j<i) (v : P (a+j)) (d : ∀ z,z<j → ¬P (a+z))
    (q : ¬wake a (2*m) m (cut a c P i)) :
    goodAt a c (wake a (2*m) m) P i ↔
      pop P (2*a-m+i) (2*a+i)%2=0 ∧
      (pop P (2*m-2) (2*m+2)+(m-4-j)+(if j=0 then J a P else 0))%2=0 := by
  have := e.eq; have := e.cm; have := e.small
  have b := initial e f low u l v d q
  have y := lowCount (a:=a) (c:=c) (l:=j+1) (r:=m-2) (by omega) (low i u)
  rw [ite_eq_left (by omega),popfull (fun t _ h=>low t h)] at y
  have v1 : pop (cut a c P i) (2*m-2) (2*m+2) = pop P (2*m-2) (2*m+2) :=
    popEq (fun z _ _=>and_iff_left (by unfold D;omega))
  have v2 : J a (cut a c P i)=J a P := by
    unfold J bit
    rw [propext (show cut a c P i (a-1) ↔ P (a-1) from and_iff_left (by unfold D;omega))]
  have v3 : tips a m i (cut a c P i) = pop P (2*a-m+i) (2*a+i) :=
    popEq (fun z _ _=>and_iff_left (by unfold D;omega))
  rw [goodAt,and_iff_right (low i u),b.value e,bulk,v1,v2,v3]
  omega

theorem pMove (e : Edge a c m) (f : Current a c (2*m) m P) (low : ∀ z,z<m-2 → P z)
    (pin : P (a-1)) (u : i<m-2) : goodAt a c (wake a (2*m) m) P i ↔
    Wn a P 0 i%2=1 ∧ pop P (2*a-m+i) (2*a+i)%2=0 ∧
    ∃ j,j<i ∧ P (a+j) ∧ (∀ z,z<j → ¬P (a+z)) ∧
      (pop P (2*m-2) (2*m+2)+(m-4-j)+(if j=0 then 1 else 0))%2=0 := by
  constructor
  · intro w
    have q := (recursion.mp w.2).1
    have n := mt (first e low pin u).mpr q
    have o : Wn a P 0 i%2=1 := by omega
    obtain ⟨x,l,r,p,z⟩ := popMin (show Wn a P 0 i≠0 by omega)
    have v : P (a+(x-a)) := by rwa [show a+(x-a)=x by omega]
    have d : ∀ y,y<x-a → ¬P (a+y) := fun y _=>z (a+y) (by omega) (by omega)
    obtain ⟨t,b⟩ := (opening e f low u (by omega) v d q).mp w
    rw [J,bit1 pin] at b
    exact ⟨o,t,x-a,by omega,v,d,b⟩
  rintro ⟨o,t,j,l,v,d,b⟩
  have q := mt (first e low pin u).mp (show Wn a P 0 i%2≠0 by omega)
  rw [opening e f low u l v d q,J,bit1 pin]
  exact ⟨t,b⟩

theorem pOff (e : Edge a c m) (f : Current a c (2*m) m P) (low : ∀ z,z<m-2 → P z)
    (pin : ¬P (a-1)) (w : lone a m P) (l : 1≤i) (u : i<m-2) :
    goodAt a c (wake a (2*m) m) P i ↔
    pop P (2*a-m+i) (2*a+i)%2=0 ∧ (pop P (2*m-2) (2*m+2)+(m-4))%2=0 := by
  have := e.eq
  have d : lone a m (cut a c P i) :=
    ⟨⟨w.1,by unfold D;omega⟩,fun t l r p=>w.2 t l r p.1⟩
  rw [opening e f low u (j:=0) l w.1 (fun _ t=>False.elim (by omega)) d.silent,J,bit0 pin]
  rfl

#print axioms pMove
#print axioms pOff
end
end EvenG.LastFront

end Twenty
