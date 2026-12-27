import TwentyLastReefLaw
namespace Twenty
open _root_.EvenH
-- LastCutBase
namespace EvenG.LastFront
open Interval Layers EvenH
noncomputable section
variable {a c m i j h t b r l u v w p x y z : Nat} {P Q : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 4000

namespace LastCut

structure Frame (a c m : Nat) (P : Board) : Prop where
  cur : Current a c (2*m) m P
  fill : ∀ z,z<5*m-1 → coast a (2*m) m z → P z


def safe (a m : Nat) (P : Board) : Prop :=
  ∀ r,r<4 → pop P a (6*m-2+r)%2=1 → pop P (9*m-2+r) (10*m-2+r)%2=1

namespace Frame

theorem low (h : Frame a c m P) : ∀ z,z<m-2 → P z :=
  fun z u => h.fill z (by omega) (.inl u)

theorem reef (h : Frame a c m P) (e : Edge a c m) : ∀ z,2*m-2≤z → z<2*m+2 → P z :=
  fun z l u => h.fill z (by have := e.small; omega) (.inr ⟨l,.inr (.inl u)⟩)

theorem belt (h : Frame a c m P) (e : Edge a c m) (l : a-1≤x) (u : x<5*m-1) : P x := by
  have := e.eq; have := e.small
  exact h.fill x u (.inr ⟨by omega,.inr (.inr l)⟩)

theorem pin (h : Frame a c m P) (e : Edge a c m) : P (a-1) :=
  h.belt e (Nat.le_refl _) (by have := e.eq; have := e.small; omega)


theorem window (h : Frame a c m P) (e : Edge a c m) (test : PTest a c m)
    (u : i<m-2) :
    goodAt a c (wake a (2*m) m) P i ↔ i%2=1 ∧ pop P (7*m+i) (8*m+i)%2=0 := by
  have := e.eq; have := e.small; have := e.odd
  rw [test h.cur h.low (h.pin e) u,show 2*a-m+i=7*m+i by omega,show 2*a+i=8*m+i by omega]
  have r:=popfull (h.reef e)
  have w : Wn a P 0 i=i := by
    unfold Wn
    rw [popfull (fun z l v=>h.belt e (by omega) (by omega))]
    omega
  rw [w]
  constructor
  · exact fun g=>⟨g.1,g.2.1⟩
  · rintro ⟨o,d⟩
    exact ⟨o,d,0,by omega,h.belt e (by omega) (by omega),by intros;omega,by rw [ite_eq_left (rfl : (0:Nat)=0)];omega⟩


theorem hit (h : Frame a c m P) (e : Edge a c m) (test : PTest a c m)
    (strip : ∀ z,7*m+1≤z → z<9*m-4 → P z)
    (l : 7*m+1≤x) (u : x<9*m-4) :
    ∃ i, goodAt a c (wake a (2*m) m) (cut a c P x) i := by
  have := e.eq; have := e.small; have := e.odd
  have F : Frame a c m (cut a c P x) :=
    ⟨h.cur.cutAt (Nat.zero_le x),fun z v p=>⟨h.fill z v p,by unfold D; omega⟩⟩
  obtain ⟨i,t,o,lo,hi⟩ : ∃ i,i<m-2 ∧ i%2=1 ∧ 7*m+i≤x ∧ x<8*m+i := by
    by_cases b : x<8*m+1
    · exact ⟨1,by omega,by omega,by omega,b⟩
    · exact ⟨m-4,by omega,by omega,by omega,by omega⟩
  have d:=popDrop (Q:=cut a c P x) lo hi (strip x l u)
    (fun z k v => and_congr_right fun _ => by unfold D; omega)
  have r:=popfull (P:=P) (l:=7*m+i) (r:=8*m+i) (fun z k v=>strip z (by omega) (by omega))
  exact ⟨i,(F.window e test t).mpr ⟨o,by omega⟩⟩

theorem early (h : Frame a c m P) (e : Edge a c m) (pt : PTest a c m) (rt : RLaw a c m)
    (strip : ∀ z,7*m+1≤z → z<9*m-4 → P z) (s : safe a m P)
    (u : x<a) : ¬goodAt a c (wake a (2*m) m) P x := by
  have := e.eq; have := e.small; have := e.odd
  intro w
  have q:=h.cur.1 _ w.1
  unfold coast at q
  by_cases b : x<m-2
  · obtain ⟨o,d⟩ := (h.window e pt b).mp w
    have r:=popfull (P:=P) (l:=7*m+x) (r:=8*m+x) (fun z k v=>strip z (by omega) (by omega))
    omega
  by_cases j : x=a-1
  · subst x
    have g:=(takeJ e h.low).mp (recursion.mp w.2).1
    exact g.2 1 (by omega) (by omega) (h.belt e (by omega) (by omega))
  obtain ⟨r,hr,rfl⟩ : ∃ r,r<4 ∧ x=2*m-2+r := ⟨x-(2*m-2),by omega,by omega⟩
  obtain ⟨d,v⟩:=(rt r hr h.cur h.low (h.reef e) (h.pin e)
    (.inl (h.belt e (by omega) (by omega)))).mp w
  have := s r hr d
  omega

theorem enable (h : Frame a c m P) (e : Edge a c m) (rt : RLaw a c m)
    (l : a≤x) (u : r<4) (d : pop (cut a c P x) a (6*m-2+r)%2=1)
    (t : pop (cut a c P x) (9*m-2+r) (10*m-2+r)%2=0) :
    ∃ i, goodAt a c (wake a (2*m) m) (cut a c P x) i := by
  have := e.eq; have := e.small
  have g : ∀ z,z<a → P z → cut a c P x z := fun z k p=>⟨p,by unfold D; omega⟩
  refine ⟨_,(rt r u (h.cur.cutAt (Nat.zero_le x)) (fun z k=>g _ (by omega) (h.low z k))
    (fun z k v=>g _ (by omega) (h.reef e z k v)) (g _ (by omega) (h.pin e)) ?_).mpr ⟨d,t⟩⟩
  by_cases b : x=a
  · exact .inr ⟨h.belt e (by omega) (by omega),by unfold D; omega⟩
  · exact .inl ⟨h.belt e (by omega) (by omega),by unfold D; omega⟩

end Frame

end LastCut
end
end EvenG.LastFront

-- LastCutDrive
namespace EvenG.LastFront
open Interval Layers EvenH
noncomputable section
variable {a c m i j h t b r l u v w p x y z : Nat} {P Q : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 4000

namespace LastCut

theorem slice (k : t≤u) (s : ∀ z,l≤z → z<u → (P z ↔ z<t)) :
    pop P l u = t-l := by
  by_cases b : l≤t
  · rw [Gap.add P b k,popfull (fun z g j=>(s z g (by omega)).mpr j),
      pop0 (fun z g j p=>by have :=(s z (by omega) j).mp p;omega),Nat.add_zero]
  · rw [pop0 (fun z g j p=>by have :=(s z g j).mp p;omega)]
    omega

namespace Frame

theorem high (h : Frame a c m P) (e : Edge a c m) (rt : RLaw a c m)
    (k : r<4) (l : 9*m-2+r≤x) (u : x<10*m-2+r) (px : P x)
    (d : pop P a (6*m-2+r)%2=1) (t : pop P (9*m-2+r) (10*m-2+r)%2=1) :
    ∃ i, goodAt a c (wake a (2*m) m) (cut a c P x) i := by
  have := e.eq; have := e.small
  apply h.enable e rt (by omega) k
  · rw [popEq (P:=cut a c P x) (Q:=P) (l:=a) (r:=6*m-2+r) (fun z _ v=>by unfold cut;exact and_iff_left (by unfold D;omega))]
    exact d
  have g:=popDrop (Q:=cut a c P x) l u px
    (fun z a b=>and_congr_right fun _=>by unfold D;omega)
  omega

theorem drive (h : Frame a c m P) (e : Edge a c m) (rt : RLaw a c m)
    (k : r<4) (l : a≤x) (u : x<6*m-2+r) (px : P x)
    (d : pop P a (6*m-2+r)%2=0) (v : t≤x+a)
    (tips : ∀ z,9*m-2+r≤z → z<x+a → (P z ↔ z<t))
    (even : (t-(9*m-2+r))%2=0) :
    ∃ i, goodAt a c (wake a (2*m) m) (cut a c P x) i := by
  have := e.eq; have := e.small; have := e.cm
  apply h.enable e rt l k
  · have g:=popDrop (Q:=cut a c P x) l u px
      (fun z a b=>and_congr_right fun _=>by unfold D;omega)
    omega
  rw [slice (t:=t) (by omega)]
  · exact even
  intro z a' b
  by_cases nz : z<x+a
  · unfold cut
    rw [tips z a' nz, and_iff_left (by unfold D; omega)]
  · exact iff_of_false (fun p=>p.2 (by unfold D;omega)) (by omega)

end Frame

end LastCut
end
end EvenG.LastFront

-- LastCutPair
namespace EvenG.LastFront
open Interval Layers EvenH
noncomputable section
variable {a c m i j h t b r l u v w p x y z : Nat} {P Q : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 4000

namespace LastCut

def loose (m r z : Nat) : Prop :=
  6*m+1≤z ∧ z<7*m+1 ∨ 9*m-4≤z ∧ z<9*m-2+r ∨ r=1 ∧ z=10*m-1

def pool (m r : Nat) (P : Board) : Board := fun z => P z ∧ loose m r z

structure Pair (a c m r p : Nat) (P : Board) : Prop where
  cur : Current a c (2*m) m P
  range : r≤2
  gap : 5*m+1≤p ∧ p%2=0 ∧ ((r=1 ∧ p=6*m) ∨ (r≠1 ∧ p≤6*m-2))
  fill : ∀ z,z<p → coast a (2*m) m z → P z
  edge : r=1 → ¬P (6*m)
  strip : ∀ z,7*m+1≤z → z<9*m-4 → P z
  tips : ∀ z,9*m-2+r≤z → z<p+a-r%2 → P z
  cap : ∀ z,P z → z<p+a
  row : ∀ q,q<4 → (pop P a (6*m-2+q)%2=1 ↔ q=r ∨ r≠1 ∧ q=2)
  even : pop (pool m r P) 0 (10*m)%2=0

namespace Pair

theorem frame (h : Pair a c m r p P) : Frame a c m P :=
  ⟨h.cur,fun z u => h.fill z (by have := h.gap; omega)⟩

theorem safeTest (h : Pair a c m r p P) (e : Edge a c m) : safe a m P := by
  have := e.eq; have := e.small; have := e.odd; have := h.range; have := h.gap
  intro q u d
  have := (h.row q u).mp d
  rw [slice (t:=p+a-r%2) (by omega)]
  · omega
  intro z l v
  exact ⟨fun g=>by have :=h.cap z g; omega,fun g=>h.tips z (by omega) g⟩

theorem upper (h : Pair a c m r p P) (e : Edge a c m) (pt : PTest a c m)
    (rt : RLaw a c m) (l : 6*m<x) (px : P x) (k : ¬loose m r x) :
    ∃ i, goodAt a c (wake a (2*m) m) (cut a c P x) i := by
  have := e.eq; have := e.small; have := h.range; have := h.gap; have := h.cap x px
  unfold loose at k
  by_cases b : x<9*m-4
  · exact h.frame.hit e pt h.strip (by omega) b
  have t:=(h.row r (by omega)).mpr (.inl rfl)
  exact h.frame.high e rt (by omega) (by omega) (by omega) px t
    (h.safeTest e r (by omega) t)

theorem lower (h : Pair a c m r p P) (e : Edge a c m) (rt : RLaw a c m)
    (l : a≤x) (u : x≤6*m) (px : P x) :
    (∃ i, goodAt a c (wake a (2*m) m) (cut a c P x) i) ∨
      r≠1 ∧ 5*m+1<x ∧ x<p ∧ x%2=1 := by
  have := e.eq; have := e.small; have := e.odd; have := h.range; have := h.gap
  have b : r=1 → x<6*m := by
    intro g
    have := h.edge g
    exact Nat.lt_of_le_of_ne u (fun k=>this (k ▸ px))
  by_cases v : (min x p+a-(9*m-2+3))%2=0
  · left
    apply h.frame.drive e rt (by omega) l (by omega) px _ (by omega) _ v
    · have :=h.row 3 (by omega); omega
    intro z lz uz
    exact ⟨fun g=>by have :=h.cap z g; omega,fun g=>h.tips z (by omega) (by omega)⟩
  by_cases w : r=1
  · left
    apply h.frame.drive e rt (r:=2) (t:=x+a) (by omega) l (by omega) px _ (by omega) _ (by omega)
    · have :=h.row 2 (by omega); omega
    intro z lz uz
    exact ⟨fun _=>uz,fun _=>h.tips z (by omega) (by omega)⟩
  right; omega

end Pair

end LastCut
end
end EvenG.LastFront

-- LastCutStep
namespace EvenG.LastFront
open Interval Layers EvenH
noncomputable section
variable {a c m i j h t b r l u v w p x y z : Nat} {P Q : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 4000

namespace LastCut

namespace Pair

theorem freeEdge (e : Edge a c m) (v : r≤2) (u : loose m r x) :
    6*m<x ∧ x<10*m ∧ (r≠1 → x<9*m) := by
  have := e.small
  unfold loose at u
  omega

theorem single (e : Edge a c m) (hr : r≤2) (p : P x) (k : loose m r x) :
    pop (pool m r (cut a c P x)) 0 (10*m)+1 = pop (pool m r P) 0 (10*m) := by
  have := e.eq; have := e.small
  have := freeEdge e hr k
  apply popDrop (x:=x) (by omega) (by omega) ⟨p,k⟩
  intro z _ v
  unfold pool cut D
  exact ⟨fun ⟨⟨b,d⟩,s⟩=>⟨⟨b,s⟩,by omega⟩,fun ⟨⟨b,s⟩,d⟩=>⟨⟨b,by omega⟩,s⟩⟩

theorem exchange (h : Pair a c m r p P) (e : Edge a c m) (px : P x) (k : loose m r x) :
    ∃ y, cut a c P x y ∧ Pair a c m r p (duo a c P x y) := by
  have := e.eq; have := e.small; have := h.gap
  have hx:=freeEdge e h.range k
  obtain ⟨y,_,_,⟨py,ky⟩,ne⟩:=popOther (x:=x) (by omega) (by omega) ⟨px,k⟩ h.even
  have hy:=freeEdge e h.range ky
  have q : cut a c P x y := ⟨py,by unfold D;omega⟩
  refine ⟨y,q,(h.cur.cutAt (Nat.zero_le x)).cutAt (Nat.zero_le y),h.range,h.gap,?_,
    fun a b=>h.edge a b.1.1,?_,?_,fun z b=>h.cap _ b.1.1,?_,?_⟩
  · exact fun z v t=>⟨⟨h.fill z v t,by unfold D;omega⟩,by unfold D;omega⟩
  · unfold loose at k ky
    exact fun z l u=>⟨⟨h.strip z l u,by unfold D;omega⟩,by unfold D;omega⟩
  · unfold loose at k ky
    exact fun z l u=>⟨⟨h.tips z l u,by unfold D;omega⟩,by unfold D;omega⟩
  · intro t v
    rw [popEq (Q:=P) (P:=duo a c P x y) (l:=a) (r:=6*m-2+t)
      (fun z _ w=>⟨fun b=>b.1.1,fun b=>⟨⟨b,by unfold D;omega⟩,by unfold D;omega⟩⟩)]
    exact h.row _ v
  · have := single e h.range px k
    have := single e h.range q ky
    have := h.even
    unfold duo;omega

theorem step (h : Pair a c m r p P) (e : Edge a c m) (px : P x)
    (d : r≠1) (k : 5*m+1<x) (l : x<p) (o : x%2=1) :
    cut a c P x (x-1) ∧ Pair a c m r (x-1) (duo a c P x (x-1)) := by
  have := e.eq; have := e.small; have := e.cm; have := e.odd; have := h.gap
  have q : cut a c P x (x-1) := ⟨h.fill _ (by omega) (by unfold coast;omega),by unfold D;omega⟩
  refine ⟨q,(h.cur.cutAt (Nat.zero_le x)).cutAt (Nat.zero_le _),h.range,by omega,?_,
    fun b=>False.elim (d b),?_,?_,?_,?_,?_⟩
  · exact fun z v t=>⟨⟨h.fill z (by omega) t,by unfold D;omega⟩,by unfold D;omega⟩
  · exact fun z u v=>⟨⟨h.strip z u v,by unfold D;omega⟩,by unfold D;omega⟩
  · intro z u v
    have :=h.range
    exact ⟨⟨h.tips z u (by omega),by unfold D;omega⟩,by unfold D;omega⟩
  · intro z b
    have := h.cap _ b.1.1
    have := b.2
    unfold D at this; omega
  · intro t v
    have := popDrop (Q:=cut a c P x) (l:=a) (r:=6*m-2+t) (by omega) (by omega) px
      (fun z a b=>and_congr_right fun _=>by unfold D;omega)
    have := popDrop (Q:=duo a c P x (x-1)) (l:=a) (r:=6*m-2+t) (by omega) (by omega) q
      (fun z a b=>and_congr_right fun _=>by unfold D;omega)
    have := h.row t v;omega
  · rw [popEq (Q:=pool m r P) (P:=pool m r (duo a c P x (x-1))) (l:=0) (r:=10*m)]
    · exact h.even
    intro z _ _
    refine ⟨fun b=>⟨b.1.1.1,b.2⟩,?_⟩
    rintro ⟨b,t⟩
    have := freeEdge e h.range t
    exact ⟨⟨⟨b,by unfold D;omega⟩,by unfold D;omega⟩,t⟩

end Pair

end LastCut
end
end EvenG.LastFront

-- LastCutPlay
namespace EvenG.LastFront
open Interval Layers EvenH
noncomputable section
variable {a c m i j h t b r l u v w p x y z : Nat} {P Q : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 4000

namespace LastCut

theorem Pair.play (e : Edge a c m) (pt : PTest a c m) (rt : RLaw a c m) (h : Pair a c m r p P) :
    Loss a c (wake a (2*m) m) P := by
  have := e.eq; have := e.small
  induction w : count P (10*m) using Nat.strongRecOn generalizing P p with
  | ind n ih =>
    refine recursion.mpr ⟨full h.frame.low (h.frame.pin e),?_⟩
    rintro ⟨x,px,win⟩
    by_cases l : x<a
    · exact h.frame.early e pt rt h.strip (h.safeTest e) l ⟨px,win⟩
    suffices (∃ i, goodAt a c (wake a (2*m) m) (cut a c P x) i) ∨
        ∃ y t, cut a c P x y ∧ Pair a c m r t (duo a c P x y) by
      rcases this with u|⟨y,t,q,j⟩
      · exact (recursion.mp win).2 u
      have dec:=size_down (Q:=duo a c P x y) (fun _ p=>p.1.1) px
        (fun p=>p.1.2 (.inl rfl)) (10*m) (by have :=h.cap _ px;have :=h.gap;omega)
      exact (recursion.mp win).2 ⟨y,q,ih _ (w ▸ dec) j rfl⟩
    by_cases u : x≤6*m
    · rcases h.lower e rt (by omega) u px with g|⟨d,k,v,o⟩
      · exact .inl g
      exact .inr ⟨_,_,h.step e px d k v o⟩
    by_cases b : loose m r x
    · obtain ⟨y,q,j⟩:=h.exchange e px b
      exact .inr ⟨y,_,q,j⟩
    exact .inl (h.upper e pt rt (by omega) px b)

theorem poolCount (e : Edge a c m) (k : r≤2) (f : ∀ z, loose m r z → P z) :
    pop (pool m r P) 0 (10*m)%2=1 := by
  have :=e.small; have :=e.odd
  have g : ∀ z,pool m r P z ↔ loose m r z := fun z=>⟨fun p=>p.2,fun p=>⟨f z p,p⟩⟩
  have q : pop (pool m r P) (9*m-2+r) (10*m)=r%2 := by
    by_cases b : r=1
    · rw [popSingle (x:=10*m-1) (by omega) (by omega) ((g _).mpr (.inr (.inr ⟨b,rfl⟩)))]
      · omega
      intro z l u p
      have h:=(g z).mp p; unfold loose at h;omega
    · rw [pop0]
      · omega
      intro z l u p
      have h:=(g z).mp p; unfold loose at h;omega
  rw [Gap.add _ (j:=6*m+1) (by omega) (by omega),Gap.add _ (l:=6*m+1) (j:=7*m+1) (by omega) (by omega),
    Gap.add _ (l:=7*m+1) (j:=9*m-4) (by omega) (by omega),
    Gap.add _ (l:=9*m-4) (j:=9*m-2+r) (by omega) (by omega),q,
    pop0 (l:=0) (r:=6*m+1) (fun z _ h p=>by have t:=(g z).mp p; unfold loose at t;omega),
    popfull (l:=6*m+1) (r:=7*m+1) (fun z l u=>(g z).mpr (.inl ⟨l,u⟩)),
    pop0 (l:=7*m+1) (r:=9*m-4) (fun z l u p=>by have t:=(g z).mp p; unfold loose at t;omega),
    popfull (l:=9*m-4) (r:=9*m-2+r) (fun z l u=>(g z).mpr (.inr (.inl ⟨l,u⟩)))]
  omega

end LastCut
end
end EvenG.LastFront

-- LastCutEnter
namespace EvenG.LastFront
open Interval Layers EvenH
noncomputable section
variable {a c m i j h t b r l u v w p x y z : Nat} {P Q : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 4000

namespace LastCut

abbrev Initial (a c m : Nat) := Front a c (coast a (2*m) m) (10*m+1)

theorem current (h : Initial a c m P) : Current a c (2*m) m P :=
  ⟨h.1,fun _ u=>False.elim (by omega),h.2.2⟩

theorem filled (e : Edge a c m) (h : Initial a c m P) (l : a≤x) (u : x≤10*m) : P x :=
  h.2.1 x (by omega) (by unfold coast;have := e.eq;omega)

structure Opening (m r p y : Nat) : Prop where
  range : r≤2
  gap : 5*m+1≤p ∧ p%2=0 ∧ ((r=1 ∧ p=6*m) ∨ (r≠1 ∧ p≤6*m-2))
  color : r=2 ↔ p=6*m-2
  live : loose m r y
  bridge : p+m≤y ∧ y≤p+3*m

theorem Opening.enter (e : Edge a c m) (h : Initial a c m P) (o : Opening m r p y) :
    Pair a c m r p (duo a c P p y) := by
  have := e.eq; have :=e.small; have :=e.cm; have :=e.odd
  have := o.range;have :=o.gap;have :=o.color;have :=o.bridge
  have k:=o.live
  have fy:=Pair.freeEdge e o.range k
  have survive : ∀ z,loose m r z → cut a c P p z := by
    intro z g
    have :=Pair.freeEdge e o.range g
    exact ⟨filled e h (by omega) (by omega),by unfold D;omega⟩
  refine ⟨((current h).cutAt (Nat.zero_le p)).cutAt (Nat.zero_le y),o.range,o.gap,?_,?_,?_,?_,?_,?_,?_⟩
  · exact fun z u t=>⟨⟨h.2.1 _ (by omega) t,by unfold D;omega⟩,by unfold D;omega⟩
  · intro b q
    have :=q.1.2
    unfold D at this;omega
  · unfold loose at k
    exact fun z u t=>⟨⟨filled e h (by omega) (by omega),by unfold D;omega⟩,by unfold D;omega⟩
  · unfold loose at k
    exact fun z u t=>⟨⟨filled e h (by omega) (by omega),by unfold D;omega⟩,by unfold D;omega⟩
  · intro z b
    have d:=b.1.2;have t:=b.2;unfold D at d t;omega
  · intro q v
    by_cases g : p<6*m-2+q
    · have d:=popDrop (Q:=duo a c P p y) (l:=a) (by omega) g
        (filled e h (by omega) (by omega)) (by
          intro z l u
          exact ⟨fun b=>⟨b.1.1,by have t:=b.1.2;unfold D at t;omega⟩,
            fun b=>⟨⟨b.1,by have :=b.2;unfold D;omega⟩,by unfold D;omega⟩⟩)
      have := popfull (P:=P) (l:=a) (r:=6*m-2+q) (fun z l u=>filled e h l (by omega))
      omega
    · rw [popfull (fun z l u=>⟨⟨filled e h l (by omega),by unfold D;omega⟩,by unfold D;omega⟩)]
      omega
  · have :=poolCount e o.range survive
    have :=Pair.single e o.range (survive _ k) k
    unfold duo;omega

end LastCut
end
end EvenG.LastFront

-- LastCutLocal
namespace EvenG.LastFront
open Interval Layers EvenH
noncomputable section
variable {a c m i j h t b r l u v w p x y z : Nat} {P Q : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 4000

namespace LastCut

theorem Opening.answer (e : Edge a c m) (pt : PTest a c m) (rt : RLaw a c m)
    (h : Initial a c m P) (o : Opening m r p y) (sel : x=p ∨ x=y) :
    ∃ i,goodAt a c (wake a (2*m) m) (cut a c P x) i := by
  have :=e.eq; have :=e.small; have :=o.gap;have :=o.bridge
  have d:=Pair.freeEdge e o.range o.live
  have g:=Pair.play e pt rt (o.enter e h)
  rcases sel with rfl|rfl
  · exact ⟨_,⟨filled e h (by omega) (by omega),by unfold D;omega⟩,g⟩
  rw [swapped] at g
  exact ⟨_,⟨filled e h (by omega) (by omega),by unfold D;omega⟩,g⟩

theorem front (e : Edge a c m) (h : Initial a c m P) : Frame a c m P :=
  ⟨current h,fun z v=>h.2.1 _ (by have := e.small;omega)⟩

theorem protect (e : Edge a c m) (h : Initial a c m P) :
    ∀ z,7*m+1≤z → z<9*m-4 → P z :=
  fun z l u=>filled e h (by have :=e.eq;omega) (by omega)

theorem parities (e : Edge a c m) (h : Initial a c m P) (k : r<4) :
    pop P a (6*m-2+r)%2=r%2 ∧ pop P (9*m-2+r) (10*m-2+r)%2=1 := by
  have :=e.eq;have :=e.small;have :=e.odd
  rw [popfull (l:=a) (fun z l u=>filled e h l (by omega)),
    popfull (l:=9*m-2+r) (fun z l u=>filled e h (by omega) (by omega))]
  omega

theorem coverage (e : Edge a c m) (pt : PTest a c m) (rt : RLaw a c m)
    (h : Initial a c m P) (l : a≤x) (u : x<10*m+1) :
    ∃ i,goodAt a c (wake a (2*m) m) (cut a c P x) i := by
  have :=e.eq; have :=e.small; have :=e.odd
  have px:=filled e h l (by omega)
  have f:=front e h
  by_cases d : 9*m-1≤x
  · obtain ⟨r,hr,b,v,w⟩ : ∃ r,r<4 ∧ r%2=1 ∧ 9*m-2+r≤x ∧ x<10*m-2+r := by
      by_cases g : x<10*m-1
      · exact ⟨1,by omega,by omega,by omega,by omega⟩
      exact ⟨3,by omega,by omega,by omega,by omega⟩
    obtain ⟨s,t⟩:=parities e h hr
    exact f.high e rt hr v w px (s.trans b) t
  by_cases k : 9*m-4≤x
  · exact Opening.answer (p:=6*m) (y:=x) (r:=1) e pt rt h
      ⟨by omega,by omega,by omega,by unfold loose;omega,by omega⟩ (.inr rfl)
  by_cases b : 7*m+1≤x
  · exact f.hit e pt (protect e h) b (by omega)
  by_cases j : 6*m<x
  · exact Opening.answer (p:=5*m+1) (y:=x) (r:=0) e pt rt h
      ⟨by omega,by omega,by omega,by unfold loose;omega,by omega⟩ (.inr rfl)
  by_cases v : x≤5*m ∨ x%2=1
  · exact f.drive e rt (r:=2) (t:=x+a) (by omega) l (by omega) px
      (parities e h (r:=2) (by omega)).1 (by omega)
      (fun z s t=>⟨fun _=>t,fun _=>filled e h (by omega) (by omega)⟩) (by omega)
  obtain ⟨r,o⟩ : ∃ r,Opening m r x (7*m) := by
    by_cases g : x=6*m
    · exact ⟨1,by omega,by omega,by omega,by unfold loose;omega,by omega⟩
    by_cases d' : x=6*m-2
    · exact ⟨2,by omega,by omega,by omega,by unfold loose;omega,by omega⟩
    exact ⟨0,by omega,by omega,by omega,by unfold loose;omega,by omega⟩
  exact o.answer e pt rt h (.inl rfl)

theorem localCut (e : Edge a c m) (pt : PTest a c m) (rt : RLaw a c m)
    (h : Initial a c m P) : ¬wake a (2*m) m P ∧
      ∀ x,x<10*m+1 → ¬goodAt a c (wake a (2*m) m) P x := by
  have f:=front e h
  refine ⟨full f.low (f.pin e),?_⟩
  intro x u
  by_cases b : x<a
  · exact f.early e pt rt (protect e h) (fun _ k _=>(parities e h k).2) b
  exact fun g=>(recursion.mp g.2).2 (coverage e pt rt h (by omega) u)

#print axioms localCut

end LastCut
end
end EvenG.LastFront

-- LastCutPhysical
namespace EvenG.LastFront
open Interval Layers EvenH
noncomputable section
variable {a c m i j h t b r l u v w p x y z : Nat} {P Q : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 4000


theorem silent (e : Edge a c m) (pt : LastCut.PTest a c m) (rt : RLaw a c m) :
    Silent a c (Physical.Board a c) (13*a-2*c+1) := by
  have :=e.eq;have :=e.small;have :=e.cm
  have g : Region a c := by unfold Region;omega
  let b:=8*a-2*c+(2*a+2*m)
  have hb : 2*a≤b := by unfold b; omega
  have mbase : b+(10*m+1)=13*a-2*c+1 := by unfold b; omega
  have any : ∀ i,a≤i → coast a (2*m) m i := by intros; unfold coast;omega
  intro Q h x u w
  have frozen : Frozen a c (Physical.Board a c) b (coast a (2*m) m) Q := by
    refine ⟨⟨h.1,fun _ v=>h.2.1 _ (by omega),h.2.2⟩,?_⟩
    intro z p k
    by_cases v : z<b+a
    · exact h.2.1 z (by omega) p
    exact False.elim (k ⟨z-b,any _ (by omega),by omega⟩)
  have view : LastCut.Initial a c m (slide b (coast a (2*m) m) Q) := by
    refine ⟨fun _ p=>p.1,fun i v p => ⟨p,h.2.1 _ (by omega) (fullAfter g hb i)⟩,?_⟩
    intro y py z pz d
    exact ⟨pz,h.2.2 (b+y) py.2 (b+z) (fullAfter g hb z) (by unfold D at d ⊢;omega)⟩
  obtain ⟨quiet,stop⟩:=LastCut.localCut e pt rt view
  obtain ⟨i,t,k⟩:=(((physical e).gate any).moves frozen quiet).mp w
  exact stop i (by unfold b at *;omega) k

#print axioms silent

end
end EvenG.LastFront

-- LastReefClose
namespace EvenG.LastFront.Reef
open Interval Layers EvenH
noncomputable section
variable {a c k n m i j r x y z t b u v : Nat} {P Q W : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000

theorem cutAt (lo:6≤c) (o:c%2=0) (q:a+4=4*c) :
    Silent a c (Physical.Board a c) (13*a+1-2*c) := by
  have e:Edge a c (c-1):=⟨by omega,by omega,by omega,by omega⟩
  rw [show 13*a+1-2*c=13*a-2*c+1 by omega]
  exact LastFront.silent e (fun {_ _}=>pMove e) (four e)

theorem low (lo:6≤c) (o:c%2=0) : Onset.low c (4*c-4) :=
  fun _ g _=>cutAt lo o (by omega) _ g

open JournalSix
theorem loses (lo:6≤c) (o:c%2=0) (q:a+4=4*c) :
    Wins a c .B (S a c) ∧ ¬∃ x,Physical.start a c x := by
  have v:=Onset.previous (by omega) o (a:=a) q (by rw [show a=4*c-4 by omega];exact low lo o)
  exact ⟨v.1,v.2.2⟩

#print axioms cutAt
#print axioms low
#print axioms loses
end
end EvenG.LastFront.Reef

end Twenty
