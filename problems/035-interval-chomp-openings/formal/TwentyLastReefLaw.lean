import TwentyLastFrontP
namespace Twenty
open _root_.EvenH
-- LastReefBase
namespace EvenG.LastFront.Reef
open Interval Layers EvenH
noncomputable section
variable {a c k n m i j r x y z t b u v : Nat} {P Q W : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000

abbrev play (a m : Nat) := wake a (2*m) m
abbrev countR (m : Nat) (P:Board) := pop P (2*m-2) (2*m+2)
abbrev countB (a m : Nat) (P:Board) := pop P a (6*m+1)
abbrev countT (m : Nat) (P:Board) := pop P (9*m-2) (10*m+1)

structure Rest (a c m : Nat) (P:Board) : Prop where
  f : Current a c (2*m) m P
  head : ∀ i, i<m-2 → P i
  pin : P (a-1)
  cap : ∀ z,P z → z<6*m+1 ∨ 9*m-2≤z ∧ z<10*m+1

structure First (a m j:Nat) (P:Board) : Prop where
  lo : j<m-3
  pt : P (a+j)
  none : ∀ i,i<j → ¬P (a+i)

def safe (j:Nat) := j=0 ∨ j%2=1

theorem noWindow (e:Edge a c m) (s:∀ z,P z → z<6*m+1 ∨ 9*m-2≤z) (u:i<m-2) :
    pop P (2*a-m+i) (2*a+i)=0 := by
  have :=e.eq;have :=e.cm;have :=e.small;have :=e.odd
  exact pop0 fun z l b h=>by have :=s _ h;omega

variable (e:Edge a c m) (p:Rest a c m P)
include e p

theorem Rest.part (h:P x) :
    x<m-2 ∨ (2*m-2≤x ∧ x<2*m+2) ∨ x=a-1 ∨
    (a≤x ∧ x<6*m+1) ∨ (9*m-2≤x ∧ x<10*m+1) := by
  have :=e.eq;have :=e.cm;have :=e.small;have :=e.odd
  have :=p.cap x h;have :=p.f.1 x h;unfold coast at this;omega

theorem Rest.step (b:2*m-2≤x) (d:x≠a-1) : Rest a c m (cut a c P x) := by
  have :=e.eq;have :=e.cm;have :=e.small;have :=e.odd
  exact ⟨p.f.cutAt (by omega),fun i r=>⟨p.head i r,by unfold D;omega⟩,
    ⟨p.pin,by unfold D;omega⟩,fun z h=>p.cap _ h.1⟩

theorem Rest.upper (b:9*m-2≤x) (h:P x) (y:Nat) (l:a≤y) (u:y≤a+1) : P y := by
  have :=e.eq;have :=e.cm;have :=e.small;have :=e.odd
  have :=p.cap x h
  exact p.f.2.2 x h y (.inr ⟨by omega,.inr (.inr (by omega))⟩) (by unfold D;omega)


theorem Rest.pair (h:First a m j P) :
    goodAt a c (play a m) P (j+1) ↔
      (countR m P+(m-4-j)+(if j=0 then 1 else 0))%2=0 := by
  have :=e.eq;have :=e.cm;have :=e.small;have :=e.odd
  have :=h.lo
  have u:j+1<m-2:=by omega
  rw [play,pMove e p.f p.head p.pin u,noWindow e (fun z v=>(p.cap z v).imp_right And.left) u]
  have k:Wn a P 0 (j+1)=1:=by
    apply popSingle (by omega) (by omega) h.pt
    intro z a₁ a₂ r
    have r':P (a+(z-a)):=by rwa [show a+(z-a)=z by omega]
    have e:¬z-a<j:=fun d=>h.none _ d r'
    omega
  rw [k]
  constructor
  · rintro ⟨_,_,i,t,b,_,v⟩
    have : i=j:=by
      have d:¬i<j:=fun d=>h.none i d b
      omega
    subst i;exact v
  exact fun r=>⟨rfl,rfl,j,by omega,h.pt,h.none,r⟩

#print axioms Rest.pair
end
end EvenG.LastFront.Reef

-- LastReefBlock
namespace EvenG.LastFront.Reef
open Interval Layers EvenH
noncomputable section
variable {a c k n m i j r x y z t b u v : Nat} {P Q W : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000

variable (e:Edge a c m) (p:Rest a c m P)
include e p

theorem Rest.low (v:First a m j P) (o:safe j) (r:countR m P=3)
    (u:i<m-2) : ¬goodAt a c (play a m) P i := by
  have :=e.eq;have :=e.cm;have :=e.small;have :=e.odd
  have :=v.lo;unfold safe at o
  rw [play,pMove e p.f p.head p.pin u]
  rintro ⟨_,_,z,_,b,n,t⟩
  have z₀:¬z<j:=fun d=>v.none _ d b
  have z₁:¬j<z:=fun d=>n _ d v.pt
  unfold countR at r
  split at t <;> omega

theorem Rest.bad (v:First a m j P) (o:¬safe j) (r:countR m P=3) :
    ¬Loss a c (play a m) P := by
  have :=e.eq;have :=e.cm;have :=e.small;have :=e.odd
  have :=v.lo;unfold safe at o
  intro h
  refine (recursion.mp h).2 ⟨_,(p.pair e v).mpr ?_⟩
  split <;> omega

theorem Rest.jBlock (r:countR m P=3) : ¬goodAt a c (play a m) P (a-1) := by
  have :=e.eq;have :=e.cm;have :=e.small;have :=e.odd
  let Q:=cut a c P (a-1)
  intro z
  have d:=(takeJ e p.head).mp (recursion.mp z.2).1
  have l:∀ i,i<m-2→Q i:=fun i w=>⟨p.head _ w,by unfold D;omega⟩
  have t:lone a m Q:=⟨⟨d.1,by unfold D;omega⟩,fun j lo hi h=>d.2 j lo hi h.1⟩
  refine (recursion.mp z.2).2 ⟨1,(pOff e (P:=Q) (p.f.cutAt (by omega)) l
    (fun h=>h.2 (.inl rfl)) t (by omega) (by omega)).mpr ?_⟩
  rw [noWindow e (fun y h=>(p.cap _ h.1).imp_right And.left) (by omega)]
  have eq:countR m Q=countR m P:=popEq (fun _ l u=>and_iff_left (by unfold D;omega))
  unfold countR at eq r;omega

theorem Rest.rBlock (v:First a m j P) (o:safe j) (r:countR m P=3)
    (l:2*m-2≤x) (u:x<2*m+2) : ¬goodAt a c (play a m) P x := by
  have :=e.eq;have :=e.cm;have :=e.small;have :=e.odd
  have :=v.lo
  rintro ⟨h,d⟩
  have t:First a m j (cut a c P x):=⟨v.lo,⟨v.pt,by unfold D;omega⟩,fun i u h=>v.none _ u h.1⟩
  have w:countR m (cut a c P x)+1=countR m P:=popDrop l u h
    (fun _ l u=>and_congr_right fun _=>by unfold D;omega)
  refine (recursion.mp d).2 ⟨_,((p.step e l (by omega)).pair e t).mpr ?_⟩
  unfold safe at o; split <;> omega

#print axioms Rest.jBlock
#print axioms Rest.rBlock
end
end EvenG.LastFront.Reef

-- LastReefFlat
namespace EvenG.LastFront.Reef
open Interval Layers EvenH
noncomputable section
variable {a c k n m i j r x y z t b u v : Nat} {P Q W : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000

abbrev down (m : Nat) (P:Board) := pop P (2*m-2) (6*m-2)+1
abbrev up (m : Nat) (P:Board) := pop P (6*m-2) (6*m+1)

structure Flat (a c m : Nat) (P:Board)  : Prop extends Rest a c m P where
  empty : ∀ z,P z → z<6*m+1
  dry : ∀ z,a≤z→z<a+(m-3)→¬P z

variable (e:Edge a c m) (p:Flat a c m P)
include e p

theorem Flat.keep (l:2*m-2≤x) (d:x≠a-1) : Flat a c m (cut a c P x) :=
  ⟨p.toRest.step e l d,fun z h=>p.empty z h.1,fun z u w h=>p.dry z u w h.1⟩

theorem Flat.only (g:goodAt a c (play a m) P x) : 2*m-2≤x ∧ x≠a-1 := by
  have :=e.eq;have :=e.cm;have :=e.small;have :=e.odd
  have miss:¬x=a-1:=by
    rintro rfl
    have t:=(takeJ e p.head).mp (recursion.mp g.2).1
    exact p.dry _ (by omega) (by omega) t.1
  refine ⟨?_,miss⟩
  by_cases u:x<m-2
  · have v:=((pMove e p.f p.head p.pin u).mp g).1
    rw [Wn,pop0 (by intro y l t;exact p.dry y (by omega) (by omega))] at v
    omega
  have :=p.f.1 x g.1;unfold coast at this;omega

omit p in
theorem Flat.takeLower (l:2*m-2≤x) (u:x<6*m-2) (h:P x) :
    down m (cut a c P x)+1=down m P := by
  have :=e.eq;have :=e.cm;have :=e.small;have :=e.odd
  have d:=popDrop (Q:=cut a c P x) l u h
    (fun z l u=>and_congr_right fun _=>by unfold D;omega)
  unfold down;omega

theorem Flat.takeUpper (l:6*m-2≤x) (h:P x) :
    up m (cut a c P x)+1=up m P ∧ down m (cut a c P x)=down m P := by
  have :=e.eq;have :=e.cm;have :=e.small;have :=e.odd
  refine ⟨popDrop l (p.empty _ h) h (fun z l u=>and_congr_right fun _=>by unfold D;omega),?_⟩
  unfold down;rw [popEq (Q:=P) (by intro z l u;exact and_iff_left (by unfold D;omega))]

theorem Flat.choose (o:down m P%2=1) : ∃ x, P x ∧ 2*m-2≤x ∧ x<6*m-2 ∧ x≠a-1 ∧
    up m (cut a c P x)=0 := by
  have :=e.eq;have :=e.cm;have :=e.small;have :=e.odd
  by_cases t:up m P=0
  · unfold down at o
    obtain ⟨x,l,u,b,g⟩:=popOther (by omega:2*m-2≤a-1) (by omega:a-1<6*m-2) p.pin (by omega)
    refine ⟨x,b,l,u,g,?_⟩
    unfold up at *
    apply pop0;intro z l u r
    have :=popDrop (Q:=fun y=>P y ∧ y≠z) l u r.1 (by intros;rfl);omega
  obtain ⟨y,l,u,b⟩:=popPoint t
  refine ⟨2*m-2,p.f.2.2 y b _ (.inr ⟨by omega,.inr (.inl (by omega))⟩)
    (by unfold D;omega),by omega,by omega,by omega,?_⟩
  exact pop0 fun _ _ _ h=>h.2 (by unfold D;omega)

#print axioms Flat.only
#print axioms Flat.choose
end
end EvenG.LastFront.Reef

-- LastReefZero
namespace EvenG.LastFront.Reef
open Interval Layers EvenH
noncomputable section
variable {a c k n m i j r x y z t b u v : Nat} {P Q W : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000

theorem counters (e:Edge a c m) :
    Counters a c (play a m) (Flat a c m) (down m) (up m) := by
  have :=e.eq;have :=e.cm;have :=e.small;have :=e.odd
  refine ⟨fun _ p=>full p.head p.pin,?_,?_⟩
  · intro P p x g
    obtain ⟨l,d⟩:=p.only e g
    refine ⟨p.keep e l d,?_⟩
    by_cases b:x<6*m-2
    · have :=Flat.takeLower e l b g.1;omega
    have :=(p.takeUpper e (by omega) g.1).1;omega
  intro P p o
  by_cases d:down m P%2=1
  · obtain ⟨x,b,l,u,g,z⟩:=p.choose e d
    have :=Flat.takeLower e l u b
    exact ⟨x,b,p.keep e l g,by omega,by omega⟩
  obtain ⟨x,l,u,b⟩:=popPoint (show up m P≠0 by omega)
  have :=p.takeUpper e l b
  exact ⟨x,b,p.keep e (by omega) (by omega),by omega,by omega⟩

theorem Flat.out (e:Edge a c m) (p:Flat a c m P) (r:countR m P=3)
    (o:countB a m P%2=0) : ¬Loss a c (play a m) P := by
  have :=e.eq;have :=e.cm;have :=e.small;have :=e.odd
  intro g
  have t:=((counters e).loss p ⟨_,p.empty⟩).mp g
  have n:pop P (2*m+2) a=1:=by
    apply popSingle (by omega) (by omega) p.pin
    intro z l u h;have :=p.f.1 z h;unfold coast at this;omega
  unfold up down at t
  rw [Gap.add _ (j:=2*m+2) (by omega) (by omega),Gap.add _ (l:=2*m+2) (j:=a) (by omega) (by omega)] at t
  unfold countB at o;unfold countR at r
  rw [Gap.add _ (j:=6*m-2) (by omega) (by omega)] at o
  omega

#print axioms Flat.out
end
end EvenG.LastFront.Reef

-- LastReefCount
namespace EvenG.LastFront.Reef
open Interval Layers EvenH
noncomputable section
variable {a c k n m i j r x y z t b u v : Nat} {P Q W : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000

variable (e:Edge a c m) (p:Rest a c m P)
include e p

theorem Rest.hasFirst (r:countR m P=3) (h:countB a m P%2=0) (l:Loss a c (play a m) P) :
    ∃ j, First a m j P ∧ safe j := by
  have :=e.eq;have :=e.cm;have :=e.small;have :=e.odd
  by_cases d:pop P a (a+(m-3))=0
  · have dry:∀ z,a≤z→z<a+(m-3)→¬P z:=by
      intro z lo u w
      have :=popDrop (P:=P) (Q:=fun x=>P x ∧ x≠z) lo u w (by intros;rfl)
      omega
    have cap:∀ z,P z→z<6*m+1:=by
      intro z v
      rcases p.cap z v with q|q
      · exact q
      exact False.elim (dry a (by omega) (by omega) (p.upper e q.1 v a (by omega) (by omega)))
    exact False.elim (Flat.out e ⟨p,cap,dry⟩ r h l)
  obtain ⟨x,b,u,v,n⟩:=popMin d
  have f:First a m (x-a) P:=⟨by omega,by rwa [show a+(x-a)=x by omega],
    fun i g=>n _ (by omega) (by omega)⟩
  exact ⟨x-a,f,Classical.byContradiction fun o=>p.bad e f o r l⟩

theorem Rest.higher (l:a≤x) (r:countR m P=3) :
    Rest a c m (cut a c P x) ∧ countR m (cut a c P x)=3 := by
  have :=e.eq;have :=e.cm;have :=e.small;have :=e.odd
  refine ⟨p.step e (by omega) (by omega),?_⟩
  exact (popEq (P:=cut a c P x) (Q:=P) (fun _ _ u=>and_iff_left (by unfold D;omega))).trans r

omit p in
theorem First.stay (v:First a m j P) (l:a≤x) (d:x≠a+j) :
    First a m j (cut a c P x) := by
  have :=e.eq;have :=e.cm;have :=e.small;have :=e.odd
  have :=v.lo
  exact ⟨v.lo,⟨v.pt,by unfold D;omega⟩,fun i l r=>v.none i l r.1⟩

omit p in
theorem dropB (l:a≤x) (u:x<6*m+1) (h:P x) :
    countB a m (cut a c P x)+1=countB a m P := by
  have :=e.eq;have :=e.cm;have :=e.small;have :=e.odd
  exact popDrop l u h (fun _ _ _=>and_congr_right fun _=>by unfold D;omega)

theorem Rest.chooseB (v:First a m j P) (b:countB a m P%2=0) :
    ∃ x,P x ∧ a≤x ∧ x<6*m+1 ∧ x≠a+j ∧ countT m (cut a c P x)=0 := by
  have :=e.eq;have :=e.cm;have :=e.small;have :=e.odd
  have :=v.lo
  by_cases z:countT m P=0
  · obtain ⟨x,l,u,h,d⟩:=popOther (by omega) (by omega) v.pt b
    refine ⟨x,h,l,u,d,pop0 ?_⟩
    intro t l u r
    have :=popDrop (Q:=fun i=>P i ∧ i≠t) l u r.1 (by intros;rfl)
    unfold countT at z;omega
  obtain ⟨t,l,u,h⟩:=popPoint z
  have a0:=p.upper e l h a (by omega) (by omega)
  have j0:j=0:=by
    by_cases w:j=0
    · exact w
    exact False.elim (v.none 0 (by omega) a0)
  exact ⟨a+1,p.upper e l h _ (by omega) (by omega),by omega,by omega,by omega,
    pop0 fun z l u h=>h.2 (by unfold D;omega)⟩

omit p in
theorem dropT (l:9*m-2≤x) (u:x<10*m+1) (h:P x) :
    countT m (cut a c P x)+1=countT m P ∧ countB a m (cut a c P x)=countB a m P := by
  have :=e.eq;have :=e.cm;have :=e.small;have :=e.odd
  exact ⟨popDrop l u h (fun _ _ _=>and_congr_right fun _=>by unfold D;omega),
    popEq (fun _ _ _=>and_iff_left (by unfold D;omega))⟩

#print axioms Rest.hasFirst
#print axioms Rest.chooseB
end
end EvenG.LastFront.Reef

-- LastReefPlay
namespace EvenG.LastFront.Reef
open Interval Layers EvenH
noncomputable section
variable {a c k n m i j r x y z t b u v : Nat} {P Q W : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000

variable (e:Edge a c m) (p:Rest a c m P)
include e p

theorem Rest.value (r:countR m P=3) (v:First a m j P) (o:safe j) :
    Loss a c (play a m) P ↔ countB a m P%2=1 ∧ countT m P%2=0 := by
  induction n:count P (10*m+1) using Nat.strongRecOn generalizing P j with
  | ind _ ih =>
    have :=e.eq;have :=e.cm;have :=e.small;have :=e.odd
    have :=v.lo
    have recur {x i:Nat} (h:P x) (l:a≤x) (q:First a m i (cut a c P x)) (s:safe i) :
        Loss a c (play a m) (cut a c P x) ↔
          countB a m (cut a c P x)%2=1 ∧ countT m (cut a c P x)%2=0 := by
      have u:=p.cap x h
      obtain ⟨f,t⟩:=p.higher e l r
      have dec:=size_down (Q:=cut a c P x) (fun _ p=>p.1) h
        (fun p=>p.2 (.inl rfl)) (10*m+1) (by omega)
      exact ih _ (n ▸ dec) f t q s rfl
    rw [recursion,and_iff_right (full p.head p.pin)]
    constructor
    · intro no
      have b:countB a m P%2=1:=by
        by_cases b:countB a m P%2=1
        · exact b
        obtain ⟨x,h,l,u,d,z⟩:=p.chooseB e v (by omega)
        have :=dropB e l u h
        exact False.elim (no ⟨x,h,(recur h l (v.stay e l d) o).mpr ⟨by omega,by omega⟩⟩)
      refine ⟨b,?_⟩
      by_cases t:countT m P%2=0
      · exact t
      obtain ⟨x,l,u,h⟩:=popPoint (show countT m P≠0 by omega)
      have :=dropT e l u h
      exact False.elim (no ⟨x,h,(recur h (by omega) (v.stay e (by omega) (by omega)) o).mpr
        ⟨by omega,by omega⟩⟩)
    rintro ⟨b,t⟩ ⟨x,h,d⟩
    rcases p.part e h with f|f|f|⟨l,u⟩|⟨l,u⟩
    · exact p.low e v o r f ⟨h,d⟩
    · exact p.rBlock e v o r f.1 f.2 ⟨h,d⟩
    · subst x;exact p.jBlock e r ⟨h,d⟩
    · have :=dropB e l u h
      obtain ⟨f,q⟩:=p.higher e l r
      obtain ⟨i,s,g⟩:=f.hasFirst e q (by omega) d
      have := (recur h l s g).mp d;omega
    have :=dropT e l u h
    have := (recur h (by omega) (v.stay e (by omega) (by omega)) o).mp d;omega

#print axioms Rest.value
end
end EvenG.LastFront.Reef

-- LastReefLaw
namespace EvenG.LastFront.Reef
open Interval Layers EvenH
noncomputable section
variable {a c k n m i j r x y z t b u v : Nat} {P Q W : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000

theorem four (e:Edge a c m) : RLaw a c m := by
  have :=e.eq;have :=e.cm;have :=e.small;have :=e.odd
  intro P r u f low full pin start
  let x:=2*m-2+r
  have l:2*m-2≤x:=by unfold x;omega
  have d:x<2*m+2:=by unfold x;omega
  have op:=full _ l d
  let Q:=cut a c P x
  have shape (z) (h:Q z) : z<6*m-2+r ∨ 9*m-2+r≤z ∧ z<10*m-2+r := by
    have :=h.2;unfold D x at this;omega
  have rest:Rest a c m Q :=
    ⟨f.cutAt (by omega),fun _ _=>⟨low _ (by omega),by unfold D;omega⟩,
      ⟨pin,by unfold D;omega⟩,fun z v=>by have :=shape _ v;omega⟩
  have count:countR m Q=3:=by
    have drop:=popDrop (Q:=Q) l d op (fun _ _ _=>and_congr_right fun _=>by unfold D;omega)
    unfold countR;rw [popfull full] at drop;omega
  have first:∃ j, First a m j Q ∧ safe j:=by
    by_cases z:P a
    · exact ⟨0,⟨by omega,⟨z,by unfold D;omega⟩,by intros;omega⟩,.inl rfl⟩
    exact ⟨1,⟨by omega,⟨start.resolve_left z,by unfold D;omega⟩,by
      intro i v h;rw [show i=0 by omega] at h;exact z h.1⟩,.inr rfl⟩
  obtain ⟨j,v,o⟩:=first
  have beq:countB a m Q=pop P a (6*m-2+r):=by
    unfold countB
    rw [Gap.add _ (j:=6*m-2+r) (by omega) (by omega),
        pop0 (l:=6*m-2+r) (by intro z l u h;have :=shape _ h;omega),Nat.add_zero]
    exact popEq fun _ _ _=>and_iff_left (by unfold D x;omega)
  have teq:countT m Q=pop P (9*m-2+r) (10*m-2+r):=by
    unfold countT
    rw [Gap.add _ (j:=9*m-2+r) (by omega) (by omega),
      pop0 (r:=9*m-2+r) (by intro z l u h;have :=shape _ h;omega),Nat.zero_add,
      Gap.add _ (j:=10*m-2+r) (by omega) (by omega),
      pop0 (l:=10*m-2+r) (by intro z l u h;have :=shape _ h;omega),Nat.add_zero]
    exact popEq fun _ _ _=>and_iff_left (by unfold D x;omega)
  rw [goodAt,and_iff_right op,←beq,←teq];exact rest.value e count v o

#print axioms four
end
end EvenG.LastFront.Reef

end Twenty
