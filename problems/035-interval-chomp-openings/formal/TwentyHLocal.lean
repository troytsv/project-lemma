import HTwo
import FreezeChain
import Onset
namespace Twenty
open _root_.EvenH
-- HFront
namespace EvenH
open Interval Layers
open EvenBase (triple)
noncomputable section
variable {a c r d x y b i j l k t v z n : Nat} {P Q : Board}
variable {m s q : Nat}

structure FieldG (a c r d m s : Nat) : Prop extends Frame a c r d where
  big : 6≤c
  step : m+1=c
  room : 2*m≤d
  zone : s+2=d

theorem FieldG.width4 (g : FieldG a c r d m s) : 4*c≤a+4 := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  omega

def Hwin (a c : Nat) (P : Board) := ∃ x, x<a ∧ goodAt a c (triple a) P x
def winRule (a r d m : Nat) (P : Board) (x : Nat) :=
  (x=a-2 ∧ bs a P 0 (a-2)%2=0 ∧ cs a P (r-2) (a-2)%2=0) ∨
  (m≤x ∧ x<d ∧ bs a P 0 x%2=0 ∧ cs a P (x-m) x%2=0)

structure Seen (a c r d m : Nat) (P : Board) : Prop where
  front : _root_.EvenH.Ready a c d P
  edge : ∀ j, r≤j → j<a → T a P j
  start : ∀ j, j<m → T a P j
  pairs : ∀ i, i<m → i%2=0 → cs a P 0 i%2=0

theorem Seen.test (g : FieldG a c r d m s) (k : Seen a c r d m P) (h : x<a) :
    goodAt a c (triple a) P x ↔ winRule a r d m P x := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  by_cases y : x=a-2
  · subst x
    rw [yMove g.toFrame (by omega) k.front (k.start _ (by omega))
      (fun j l u=>k.edge _ l (by omega)),winRule,and_iff_right rfl,
      or_iff_left (by rintro ⟨_,j,_⟩; omega)]
  by_cases l : m≤x ∧ x<d
  · rw [late g.toFrame k.front (by omega) l.2,show x+1-c=x-m by omega,winRule,
      or_iff_right (fun h=>y h.1),and_iff_right l.1,and_iff_right l.2]
  refine iff_of_false ?_ (fun w=>w.elim (fun q=>y q.1) (fun q=>l ⟨q.1,q.2.1⟩))
  intro p
  have u := k.front.1 _ p.1; unfold deck hole at u
  by_cases z : x=0
  · subst x
    have v := (zero g.toFrame k.front).mp p
    unfold bs at v; rw [popfull k.edge] at v; omega
  by_cases t : x<d
  · exact shortFail g.toFrame g.width4 k.front (by omega) (by omega)
      (fun j v=>k.start j (by omega)) (fun j v b=>k.edge j (by omega) b)
      (k.pairs x (by omega)) p
  have o : x=a-3 ∨ x=a-1 := by omega
  have w := (endPair g.toFrame k.front (x:=x) (i:=1)
    (by omega) h (by omega) (by omega) (by omega) (fun j v=>k.start _ (by omega))
    (fun j v u=>k.edge _ (by omega) (by omega))).1
  exact (recursion.mp p.2).2 ⟨_,w⟩

theorem Seen.noA (g : FieldG a c r d m s) (k : Seen a c r d m P)
    (one : bs a P 0 (a-2)%2=1 ∨ cs a P (r-2) (a-2)%2=1)
    (two : ∀ x, m≤x → x<d → bs a P 0 x%2=0 → cs a P (x-m) x%2=1) : ¬Hwin a c P := by
  rintro ⟨x,h,p⟩
  rcases (k.test g h).mp p with ⟨_,o,t⟩|⟨u,v,o,t⟩
  · omega
  have := two _ u v o; omega

end
end EvenH

-- HFull
namespace EvenH
open Interval Layers
open EvenBase (triple)
noncomputable section
variable {a c r d x y b i j l k t v z n : Nat} {P Q : Board}
variable {m s q : Nat}

structure AllB (a c d s : Nat) (P : Board) : Prop where
  front : _root_.EvenH.Ready a c d P
  full : ∀ j, j<a → T a P j
  strip : ∀ j, j<s → C a P j

theorem AllB.zero (g : FieldG a c r d m s) (k : AllB a c d s P) :
    Hwin a c P ↔ cs a P (r-2) (a-2)%2=0 := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have seen : Seen a c r d m P :=
    ⟨k.front,fun j _ h=>k.full _ h,fun j h=>k.full _ (by omega),by
      intro i u o; unfold cs; rw [popfull (fun j _ h=> k.strip j (by omega))]; omega⟩
  have eq (x) (l : x≤a) : bs a P 0 x=x := by
    unfold bs; rw [popfull (fun j _ h=>k.full j (by omega))]; omega
  constructor
  · intro z
    apply Classical.byContradiction; intro n
    refine seen.noA g (.inr (by omega)) ?_ z
    intro x l h p; rw [eq x (by omega)] at p
    unfold cs; rw [popfull (fun j _ u=>k.strip j (by omega))]; omega
  intro z
  exact ⟨a-2,by omega,(seen.test g (by omega)).mpr (.inl
    ⟨rfl,by rw [eq _ (by omega)]; omega,z⟩)⟩

theorem AllB.initial (a c d s : Nat) : AllB a c d s (deck a d) :=
  ⟨EvenH.initial ..,fun _ _=>.inr (by omega),fun _ _=>.inr (by omega)⟩

theorem fixB (g : FieldG a c r d m s) (k : _root_.EvenH.Ready a c d P)
    (top : ∀ j, r≤j → j<a → T a P j) (h : i<a) (w : i=0 ∨ r≤i) :
    Hwin a c (cut a c P (a+i)) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have f := k.cutAt (Nat.le_add_right a i)
  rcases w with hx|l
  · subst i
    refine ⟨1,by omega,firstA g.toFrame f (fun v=>v.2 (.inl rfl)) ?_⟩
    intro j v u; exact (topMove (by omega) u).mpr ⟨top j (by omega) u,by omega⟩
  refine ⟨0,by omega,(EvenH.zero g.toFrame f).mpr ?_⟩
  have j := (hd g.toRange l h (top _ l h)).2
  unfold high at j; rw [popfull top] at j; unfold bs; omega

theorem Hwin.blocks (u : Hwin a c P) : ¬Loss a c (triple a) P := by
  obtain ⟨x,_,w⟩ := u
  exact fun v=>(recursion.mp v).2 ⟨x,w⟩

theorem atY (g : FieldG a c r d m s) (k : _root_.EvenH.Ready a c d P)
    (zero : T a P 0) (top : ∀ j, r≤j → j<a → T a P j)
    (b : bs a P 0 (a-2)%2=0) (t : cs a P (r-2) (a-2)%2=0) :
    Hwin a c P := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  exact ⟨a-2,by omega,(yMove g.toFrame (by omega) k zero
    (fun j l h => top j l (by omega))).mpr ⟨b,t⟩⟩

end
end EvenH

-- HPost
namespace EvenH
open Interval Layers
open EvenBase (triple)
noncomputable section
variable {a c r d x y b i j l k t v z n : Nat} {P Q : Board}
variable {m s q : Nat}

def E3 (a : Nat) (P : Board) (j : Nat) := P (3*a+j)
def ds (a : Nat) (P : Board) (l u : Nat) := pop (E3 a P) l u

/-- A single missing B, and the exact support restrictions it forces. -/
structure Post (a c d m i : Nat) (P : Board) : Prop where
  front : _root_.EvenH.Ready a c d P
  atB : ∀ j, j<a → (T a P j ↔ j≠i)
  roof : ∀ z, 2*a≤z → P z → z<2*a+i ∨ 3*a+(i-m)≤z ∧ z<3*a+i

theorem Post.stay (p : Post a c d m i P) (l : 2*a≤x) :
    Post a c d m i (cut a c P x) :=
  ⟨p.front.cutAt (by omega),fun j h=>(skipC l h).trans (p.atB _ h),
    fun y b t=> p.roof _ b t.1⟩

theorem Post.size (p : Post a c d m i P) (z) (q : P z) : z<3*a+i := by
  by_cases v : 2*a≤z
  · have := p.roof _ v q; omega
  omega

theorem Post.count (p : Post a c d m i P) (u : x≤a) :
    bs a P 0 x=if i<x then x-1 else x := by
  split
  next l =>
    have v := popDrop (P:=fun _=>True) (Q:=T a P) (Nat.zero_le _) l True.intro (by
      intro j _ h; rw [true_and,p.atB j (by omega)])
    rw [popfull (P:=fun _=>True) (by intros; trivial)] at v
    unfold bs; omega
  next h =>
    unfold bs; rw [popfull (fun j _ t=>(p.atB _ (by omega)).mpr (by omega))]; omega

theorem Post.top (p : Post a c d m i P) (u : i<r) (l : r≤j) (h : j<a) : T a P j :=
  (p.atB j h).mpr (by omega)

theorem Post.bound (p : Post a c d m i P) (h : j<a) (v : C a P j) : j<i := by
  have := p.roof (2*a+j) (by omega) v; omega

theorem Post.nextB (g : FieldG a c r d m s) (p : Post a c d m i P)
    (l : m≤i) (u : i<r) (h : j<a) (q : T a P j) :
    Hwin a c (cut a c P (a+j)) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  by_cases b : j=0 ∨ r≤j
  · exact fixB g p.front (fun _ => p.top u) h b
  have f := p.front.cutAt (Nat.le_add_right a j)
  have ne := (p.atB j h).mp q
  refine atY g f ((topMove h (by omega)).mpr ⟨(p.atB _ (by omega)).mpr (by omega),by omega⟩)
    (fun k e v=>(topMove h v).mpr ⟨p.top u e v,by omega⟩) ?_ ?_
  · have v := popDrop (Q:=T a (cut a c P (a+j))) (Nat.zero_le _)
      (show j<a-2 by omega) q (fun t _ w=>topMove h (by omega))
    have t := p.count (x:=a-2) (by omega)
    rw [ite_eq_left (show i<a-2 by omega)] at t
    unfold bs at *; omega
  unfold cs
  rw [pop0 (by
    intro y e v z
    have := p.bound (j:=y) (by omega) z.1
    have := z.2; unfold D at this; omega)]

theorem post (g : FieldG a c r d m s) (k : AllB a c d s P) (l : m≤i) (u : i<r) :
    Post a c d m i (cut a c P (a+i)) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  refine ⟨k.front.cutAt (by omega),?_,?_⟩
  · intro j h; rw [topMove (by omega) h,and_iff_right (k.full j h)]
  intro z b p; have := p.2; unfold D at this; omega

end
end EvenH

-- HWindow
namespace EvenH
open Interval Layers
open EvenBase (triple)
noncomputable section
variable {a c r d x y b i j l k t v z n : Nat} {P Q : Board}
variable {m s q : Nat}

structure Window (a c r d m s i q : Nat) (P : Board) extends Post a c d m i P where
  floor : d≤m+i
  up : i<r
  valid : i%2=1 ∨ s<i
  base : q=0 ∨ q=2 ∧ i=m
  stock : ∀ j, j<min i s → (C a P j ↔ q≤j)

theorem Window.still (f : Window a c r d m s i q P) (l : 2*a+min i s≤x) :
    Window a c r d m s i q (cut a c P x) :=
  ⟨f.toPost.stay (by omega),f.floor,f.up,f.valid,f.base,
    fun j h=> (before (by omega)).trans (f.stock _ h)⟩

theorem Window.countC (g : FieldG a c r d m s) (f : Window a c r d m s i q P)
    (l : v≤a) (w : v≤s ∨ i≤s) :
    cs a P b v = min v i - max b q := by
  have := g.eq; have := g.big; have := f.up
  unfold cs
  rw [Gap.intervalPop (fun _=> True) _ (b:=max b q) (d:=min v i)
    (by omega) (by omega) ?_,popfull (by intros; trivial)]
  intro j t h
  rw [true_and]
  by_cases n : j<i
  · rw [f.stock j (by omega)]; omega
  exact iff_of_false (fun p=>n (f.toPost.bound (by omega) p)) (by omega)

theorem Window.seen (g : FieldG a c r d m s) (p : Window a c r d m s i q P) :
    Seen a c r d m P := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have := p.floor; have := p.base
  refine ⟨p.front,fun _=>p.toPost.top p.up,fun j u=>(p.atB _ (by omega)).mpr (by omega),?_⟩
  intro j l h
  rw [p.countC g (by omega) (by omega)]; omega

theorem Window.noA (g : FieldG a c r d m s) (p : Window a c r d m s i q P) :
    ¬Hwin a c P := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have := p.floor; have := p.up; have := p.valid; have := p.base
  refine Seen.noA g (p.seen g) (.inl ?_) ?_
  · rw [p.toPost.count (by omega),ite_eq_left (show i<a-2 by omega)]; omega
  intro x l u b
  rw [p.toPost.count (by omega)] at b
  split at b
  · rw [p.countC g (by omega) (by omega)]; omega
  rw [p.countC g (by omega) (by omega)]; omega

end
end EvenH

-- HFixC
namespace EvenH
open Interval Layers
open EvenBase (triple)
noncomputable section
variable {a c r d x y b i j l k t v z n : Nat} {P Q : Board}
variable {m s q : Nat}

theorem fixedBy (g : FieldG a c r d m s) (f : _root_.EvenH.Ready a c d P)
    (p : C a P j) (l : m≤x) (h : x<d) (u : x-m≤j) (v : j<x)
    (b : bs a P 0 x%2=0) (e : cs a P (x-m) x%2=1) :
    Hwin a c (cut a c P (2*a+j)) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have y : bs a (cut a c P (2*a+j)) 0 x=bs a P 0 x :=
    popEq (fun y _ z=>skipC (by omega) (by omega))
  have z : cs a (cut a c P (2*a+j)) (x-m) x+1=cs a P (x-m) x := by
    apply popDrop u v p
    intro y _ k; exact and_congr_right fun _=>by unfold D; omega
  refine ⟨x,by omega,(late g.toFrame (f.cutAt (by omega)) (by omega) h).mpr ⟨by omega,?_⟩⟩
  rw [show x+1-c=x-m by omega]; omega

theorem fixAt0 (g : FieldG a c r d m s) (f : _root_.EvenH.Ready a c d P)
    (b : ∀ j, j<m → T a P j) (t : ∀ j, r≤j → j<a → T a P j)
    (p : C a P 1) :
    Hwin a c (cut a c P (2*a+0)) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  exact ⟨2,by omega,attackTwo g.toFrame (by omega) g.width4 (f.cutAt (by omega))
    (fun j h=>(skipC (by omega) (by omega)).mpr (b _ (by omega)))
    (fun j l h=>(skipC (by omega) h).mpr (t _ (by omega) h))
    (fun u=>u.2 (.inl rfl)) ⟨p,by unfold D; omega⟩⟩

theorem fixWhole (g : FieldG a c r d m s) (f : _root_.EvenH.Ready a c d P)
    (b : ∀ j, j<k → T a P j) (u : ∀ j, j<k → C a P j)
    (l : m+1≤k) (h : k≤s) (e : k%2=0) (z : 1≤j) (w : j<k) :
    Hwin a c (cut a c P (2*a+j)) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  let x := max (m+1) (j+1+(j+1)%2)
  have p : x≤k ∧ j<x ∧ x-m≤j ∧ x%2=0 ∧ m≤x := by
    unfold x; omega
  refine fixedBy g f (u j w) (x:=x) (by omega) (by omega) (by omega) (by omega) ?_ ?_
  · unfold bs; rw [popfull (fun y _ v=> b y (by omega))]; omega
  unfold cs; rw [popfull (fun y _ v=> u y (by omega))]; omega

theorem AllB.protect (g : FieldG a c r d m s) (f : AllB a c d s P)
    (w : j<s) : Hwin a c (cut a c P (2*a+j)) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  by_cases z : j=0
  · subst j; exact fixAt0 g f.front (fun j h=> f.full j (by omega))
      (fun j _ h=>f.full j h) (f.strip _ (by omega))
  exact fixWhole g f.front (fun j h=>f.full j (by omega)) f.strip
    (by omega) (by omega) (by omega) (by omega) w

end
end EvenH

-- HLastC
namespace EvenH
open Interval Layers
open EvenBase (triple)
noncomputable section
variable {a c r d x y b i j l k t v z n : Nat} {P Q : Board}
variable {m s q : Nat}

theorem Window.protect (g : FieldG a c r d m s) (f : Window a c r d m s i q P)
    (h : j<min i s) (l : 2≤j ∨ i≠m ∧ q=0) (p : C a P j) :
    Hwin a c (cut a c P (2*a+j)) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have := f.floor; have := f.base; have := f.valid
  by_cases small : i=m
  · refine fixedBy g f.front p (x:=m+2) (by omega) (by omega) (by omega) (by omega) ?_ ?_
    · rw [f.toPost.count (by omega),ite_eq_left (show i<m+2 by omega)]; omega
    rw [f.countC g (by omega) (by omega)]; omega
  have z : q=0 := by omega
  by_cases zero : j=0
  · subst j; have w := f.seen g
    exact fixAt0 g f.front w.start w.edge ((f.stock 1 (by omega)).mpr (by omega))
  by_cases last : j+1=i
  · refine fixedBy g f.front p (x:=i+2) (by omega) (by omega) (by omega) (by omega) ?_ ?_
    · rw [f.toPost.count (by omega),ite_eq_left (show i<i+2 by omega)]; omega
    rw [f.countC g (by omega) (by omega)]; omega
  let b := min (i-i%2) s
  have bound : m+1≤b ∧ b≤s ∧ b≤i ∧ b%2=0 ∧ j<b := by unfold b; omega
  exact fixWhole g f.front (k:=b) (fun y u=>(f.atB y (by omega)).mpr (by omega))
    (fun y u=>(f.stock _ (by omega)).mpr (by omega)) (by omega) (by omega)
    (by omega) (by omega) (by omega)

theorem Window.below (g : FieldG a c r d m s) (f : Window a c r d m s i q P)
    (w : goodAt a c (triple a) P x) : 2*a≤x := by
  have := f.floor; have := g.room
  by_cases h : x<a
  · exact False.elim (f.noA g ⟨x,h,w⟩)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt h)
  apply Nat.le_of_not_gt; intro t
  exact (f.toPost.nextB g (by omega) f.up (j:=j) (by omega) w.1).blocks w.2

theorem Window.noFirst (g : FieldG a c r d m s) (f : Window a c r d m s i 0 P) :
    Hwin a c (cut a c P (2*a+0)) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have := f.floor; have w := f.seen g
  exact fixAt0 g f.front w.start w.edge ((f.stock 1 (by omega)).mpr (by omega))

end
end EvenH

-- HBoundary
namespace EvenH
open Interval Layers
open EvenBase (triple)
noncomputable section
variable {a c r d x y b i j l k t v z n : Nat} {P Q : Board}
variable {m s q : Nat}

theorem Window.both (g : FieldG a c r d m s) (f : Window a c r d m s m 0 P) :
    Window a c r d m s m 2 (duo a c P (2*a+1) (2*a+0)) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  refine ⟨(f.toPost.stay (by omega)).stay (by omega),f.floor,f.up,f.valid,
    .inr ⟨rfl,rfl⟩,?_⟩
  intro j h
  have p := (f.stock _ h).mpr (Nat.zero_le j)
  constructor
  · intro t; have := t.2; have := t.1.2; unfold D at *; omega
  intro v; exact ⟨⟨p,by unfold D; omega⟩,by unfold D; omega⟩

theorem Window.emptyLoss (g : FieldG a c r d m s) (f : Window a c r d m s m 2 P) :
    Loss a c (triple a) P := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have gone : ¬C a P 0 := fun t => by have := (f.stock _ (by omega)).mp t; omega
  refine recursion.mpr ⟨fun u=>u.1 (_root_.EvenH.Ready.ends g.toFrame f.front (by omega) (by omega)),?_⟩
  rintro ⟨x,p,w⟩
  have v := f.below g (x:=x) ⟨p,w⟩
  rcases f.roof _ v p with h|h
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le v
    have e := (f.stock j (by omega)).mp p
    exact (f.protect g (by omega) (.inl e) p).blocks w
  exact gone (f.front.2.2 x p _ (.inr (by omega)) (by unfold D; omega))

theorem Window.support (g : FieldG a c r d m s) (f : Window a c r d m s i 0 P)
    (u : goodAt a c (triple a) P x) : 2*a+min i s≤x := by
  have v := f.below g u
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le v
  apply Nat.le_of_not_gt; intro t
  by_cases z : j=0
  · subst j; exact (f.noFirst g).blocks u.2
  by_cases h : 2≤j ∨ i≠m ∧ 0=0
  · exact (f.protect g (j:=j) (by omega) h u.1).blocks u.2
  have l : j=1 := by omega
  have k : i=m := by omega
  subst j; subst i
  have := g.room; have := g.zone; have := g.step; have := g.big
  exact (recursion.mp u.2).2 ⟨2*a+0,(before (by omega)).mpr ((f.stock 0 (by omega)).mpr
    (Nat.zero_le _)),(f.both g).emptyLoss g⟩

end
end EvenH

-- HWindows
namespace EvenH
open Interval Layers
open EvenBase (triple)
noncomputable section
variable {a c r d x y b i j l k t v z n : Nat} {P Q : Board}
variable {m s q : Nat}

def span (l u : Nat) (x : Nat) := l≤x ∧ x<u

theorem windowClear (g : FieldG a c r d m s) (u : i<r) :
    Clearing a c (triple a) (Window a c r d m s i 0)
      (span (2*a+min i s) (3*a+min i s)) (span (3*a+min i s) (3*a+i)) (3*a+i) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro x h; unfold span at h; omega
  · intro x y h t; unfold span at h; unfold D at t; omega
  · intro x y h t; unfold span at h t; unfold D; omega
  · intro Q f t; exact t.1 (_root_.EvenH.Ready.ends g.toFrame f.front (by omega) (by omega))
  · intro Q f x w
    have := f.support g w; have := f.toPost.size _ w.1
    unfold span; omega
  · intro Q f x h _; unfold span at h; exact f.still (by omega)
  intro Q f z h p; unfold span at h
  refine ⟨2*a+min i s,⟨by omega,by omega⟩,
    f.front.2.2 _ p _ (.inr (by omega)) (by unfold D; omega),?_⟩
  intro y v; unfold span at v; unfold D; omega

theorem tallySpan (P : Board) (h : u≤b) : tally b (span l u) P=pop P l u :=
  Gap.intervalPop _ _ (Nat.zero_le l) h (fun _ _ _ => and_comm)

theorem windowLoss (g : FieldG a c r d m s) (f : Window a c r d m s i 0 P) :
    Loss a c (triple a) P ↔
    pop P (2*a+min i s) (3*a+min i s)%2=0 ∧ pop P (3*a+min i s) (3*a+i)%2=0 := by
  rw [(windowClear g f.up).loss f ⟨_,f.toPost.size⟩,tallySpan _ (by omega),tallySpan _ (by omega)]

theorem windowStart (g : FieldG a c r d m s) (k : AllB a c d s P)
    (v : d≤m+i) (u : i<r) (z : i%2=1 ∨ s<i) :
    Window a c r d m s i 0 (cut a c P (a+i)) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  refine ⟨post g k (by omega) u,v,u,z,.inl rfl,?_⟩
  intro j h; exact iff_of_true ⟨k.strip _ (by omega),by unfold D; omega⟩ (Nat.zero_le _)

theorem testWindow (g : FieldG a c r d m s) (k : AllB a c d s P)
    (v : d≤m+i) (u : i<r) (z : i%2=1 ∨ s<i) :
    goodAt a c (triple a) P (a+i) ↔
    (cs a P (min i s) i + ds a P (i-m) (min i s))%2=0 ∧
    ds a P (max (i-m) (min i s)) i%2=0 := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  rw [goodAt,and_iff_right (show P (a+i) from k.full i (by omega)),
    windowLoss g (windowStart g k v u z),Gap.add _ (j:=3*a) (by omega) (by omega)]
  unfold cs ds C E3
  rw [←offsetPop,←offsetPop,←offsetPop,
    Gap.intervalPop P (cut a c P (a+i)) (show 2*a+min i s≤2*a+min i s by omega)
      (show 2*a+i≤3*a by omega) (by
        intro y l h; exact and_congr_right fun _=>by unfold D; omega),
    Gap.intervalPop P (cut a c P (a+i)) (show 3*a≤3*a+(i-m) by omega)
      (show 3*a+min i s≤3*a+min i s by omega) (by
        intro y l h; exact and_congr_right fun _=>by unfold D; omega),
    Gap.intervalPop P (cut a c P (a+i)) (show 3*a+min i s≤3*a+max (i-m) (min i s) by omega)
      (show 3*a+i≤3*a+i by omega) (by
        intro y l h; exact and_congr_right fun _=>by unfold D; omega)]

#print axioms testWindow

end
end EvenH

-- HBList
namespace EvenH
open Interval Layers
open EvenBase (triple)
noncomputable section
variable {a c r d x y b i j l k t v z n : Nat} {P Q : Board}
variable {m s q : Nat}

theorem failSmallB (g : FieldG a c r d m s) (k : AllB a c d s P) (h : i+m<d) :
    Hwin a c (cut a c P (a+i)) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  refine ⟨s+1,by omega,(late g.toFrame (k.front.cutAt (by omega)) (by omega)
    (by omega)).mpr ⟨?_,?_⟩⟩
  · have b := popDrop (P:=T a P) (Q:=T a (cut a c P (a+i))) (Nat.zero_le _)
      (show i<s+1 by omega) (k.full i (by omega)) (fun z _ u=>topMove (by omega) (by omega))
    rw [popfull (P:=T a P) (fun z _ u=>k.full z (by omega))] at b; unfold bs; omega
  unfold cs
  rw [pop0 (by intro j l u p; have := p.2; unfold D at this; omega)]

theorem failEvenB (g : FieldG a c r d m s) (k : AllB a c d s P)
    (l : d≤m+i) (h : i≤s) (v : i%2=0) : Hwin a c (cut a c P (a+i)) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have p := post g k (i:=i) (by omega) (by omega)
  refine ⟨i+1,by omega,(late g.toFrame p.front (by omega) (by omega)).mpr ⟨?_,?_⟩⟩
  · rw [p.count (by omega),ite_eq_left (show i<i+1 by omega)]; omega
  unfold cs
  rw [Gap.intervalPop (fun _=> True) _ (b:=i+1+1-c) (d:=i) (by omega) (by omega) ?_,
    popfull (by intros; trivial)]
  · omega
  intro j w u
  rw [true_and]
  exact ⟨fun t=>⟨w,p.bound (by omega) t⟩,fun t=>⟨k.strip j (by omega),by unfold D; omega⟩⟩

def windowRule (a r d m s : Nat) (P : Board) (i : Nat) :=
  d≤m+i ∧ i<r ∧ (i%2=1 ∨ s<i) ∧
  (cs a P (min i s) i + ds a P (i-m) (min i s))%2=0 ∧
  ds a P (max (i-m) (min i s)) i%2=0

theorem listB (g : FieldG a c r d m s) (k : AllB a c d s P) (h : i<a) :
    goodAt a c (triple a) P (a+i) ↔ windowRule a r d m s P i := by
  by_cases w : d≤m+i ∧ i<r ∧ (i%2=1 ∨ s<i)
  · rw [testWindow g k w.1 w.2.1 w.2.2,windowRule,and_iff_right w.1,
      and_iff_right w.2.1,and_iff_right w.2.2]
  refine iff_of_false (fun v=>?_ ) (fun q=>w ⟨q.1,q.2.1,q.2.2.1⟩)
  by_cases l : r≤i
  · exact (fixB g k.front (fun j _ u=>k.full j u) h (.inr l)).blocks v.2
  by_cases u : i+m<d
  · exact (failSmallB g k u).blocks v.2
  exact (failEvenB g k (i:=i) (by omega) (by omega) (by omega)).blocks v.2

#print axioms AllB.zero
#print axioms listB

end
end EvenH

-- HLocal
namespace EvenH
open Interval Layers
open EvenBase (triple)
noncomputable section
variable {a c r d x y b i j l k t v z n : Nat} {P Q : Board}
variable {m s q : Nat}

theorem field (hc : 6≤c) (w : 4*c≤a+4) (u : a%2=0) (v : c%2=0) :
    FieldG a c (a+1-c) (a+2-2*c) (c-1) (a-2*c) := by
  refine ⟨⟨⟨?_,?_,?_,?_⟩,?_,?_,?_,?_,?_⟩,?_,?_,?_,?_⟩ <;> omega

theorem slideFront (U : Board) (f : Front a c P (b+t) Q)
    (h : ∀ j, U j → P (b+j)) : Front a c U t (slide b U Q) := by
  refine ⟨fun _ p=>p.1,fun j l w=>⟨w,f.2.1 _ (by omega) (h j w)⟩,?_⟩
  intro y p x l d
  exact ⟨l,f.2.2 _ p.2 _ (h x l) (by unfold D at *; omega)⟩

theorem localFirst (g : Frame a c r d) :
    Local a c off (Physical.Board a c) (4*a-c) (deck a d) (triple a) := by
  have := g.eq; have := g.len; have := g.width; have := g.four
  have := g.even; have := g.dEven; have := g.par
  have t := EvenBase.projection g.grid
  rw [g.board,show 3*a+(r-1)=4*a-c by omega] at t
  exact t

theorem moveFirst (g : Frame a c r d) (f : Front a c (Physical.Board a c) (4*a-c+t) P)
    (h : a≤t) : goodAt a c off P x ↔
      ∃ j, x=4*a-c+j ∧ goodAt a c (triple a) (slide (4*a-c) (deck a d) P) j := by
  have := g.eq; have := g.len; have := g.width; have := g.four
  have := g.even; have := g.dEven; have := g.par
  have u : Frozen a c (Physical.Board a c) (4*a-c) (deck a d) P := by
    refine ⟨⟨f.1,fun i e v=> f.2.1 _ (by omega) v,f.2.2⟩,?_⟩
    intro y v n
    apply f.2.1 _ _ v
    apply Nat.lt_of_not_ge
    intro k; exact n ⟨y-(4*a-c),.inr (by omega),by omega⟩
  have b := slideFront (deck a d) f (fun j _=>fullAfter g.grid.region (by omega) j)
  exact ((localFirst g).gate (fun _ l=>.inr (by omega))).moves u
    (fun w=>w.1 (b.2.1 _ (by omega) (.inr (by omega))))

theorem ruleA (g : FieldG a c r d m s) (k : AllB a c d s P) (u : x<a) :
    goodAt a c (triple a) P x ↔ x=a-2 ∧ cs a P (r-2) (a-2)%2=0 := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have seen : Seen a c r d m P :=
    ⟨k.front,fun j _ h=>k.full _ h,fun j h=>k.full _ (by omega),by
      intro i u o; unfold cs; rw [popfull (fun j _ h=> k.strip j (by omega))]; omega⟩
  have eq (x) (l : x≤a) : bs a P 0 x=x := by
    unfold bs; rw [popfull (fun j _ h=>k.full j (by omega))]; omega
  rw [seen.test g u,winRule,eq _ (by omega),eq _ (by omega)]
  refine ⟨?_,fun q=>.inl ⟨q.1,by omega,q.2⟩⟩
  rintro (⟨l,_,t⟩|⟨h,l,e,t⟩)
  · exact ⟨l,t⟩
  unfold cs at t
  rw [popfull (fun j _ v=>k.strip j (by omega))] at t; omega

end
end EvenH

end Twenty
