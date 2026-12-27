import TwentyGPhysical
namespace Twenty
open _root_.EvenH
-- GStock
namespace EvenG
open Interval Layers EvenH
noncomputable section
variable {a c r d x y b i j l k t v z n m s q u w p : Nat} {P Q : Board}

/-- C-zero is free except at the lower endpoint. -/
structure Stock (a c d m : Nat) (P : Board) : Prop where
  front : Full a c d P
  full : ∀ j, j<a → T a P j
  stock : ∀ j, j<d → (1≤j ∨ d=2*m) → C a P j

def baseWin (a c d m : Nat) (P : Board) := ∃ x, x<a ∧ win a c d m P x

theorem flag (g : F a c r d m s) (f : Full a c d P) : ¬bell d m P := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  exact shut (i:=m-1) (by omega) (by omega) (headA g f (by omega))

theorem Stock.ready (g : F a c r d m s) (h : Stock a c d m P) : ReadyG a c r d m P := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  exact ⟨h.front,fun _ l=>h.full _ (by omega),fun _ _=>h.full _⟩

theorem Stock.check (g : F a c r d m s) (h : Stock a c d m P) (l : x<a) :
    win a c d m P x ↔ x=a-2 ∧ cs a P (r-2) (a-2)%2=0 := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have count (j : Nat) (v : j≤a) : bs a P 0 j=j := by
    unfold bs; rw [popfull (fun _ _ l=>h.full _ (by omega))]; omega
  rw [chooseA g (h.ready g) l,choose,count _ (by omega),count x (by omega)]
  refine ⟨?_,fun e=>.inl ⟨e.1,by omega,e.2⟩⟩
  rintro (⟨k,_,u⟩|⟨_,b,t⟩|⟨q,z,k,t⟩)
  · exact ⟨k,u⟩
  · unfold cs at t
    rw [popfull (fun _ _ s=>h.stock _ (by omega) (.inr b))] at t; omega
  unfold cs at t
  rw [popfull (fun _ i j=>h.stock _ (by omega) (.inl (by omega)))] at t; omega

theorem Stock.tail (g : F a c r d m s) (k : Stock a c d m P)
    (l : r≤i) (h : i<a) : baseWin a c d m (cut a c P (a+i)) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  refine ⟨0,by omega,(zero g (k.front.cutAt (by omega))).mpr ?_⟩
  have p := popDrop (P:=T a P) (Q:=T a (cut a c P (a+i))) l h (k.full i h)
    (fun z _ u=>topMove h u)
  rw [popfull (P:=T a P) (fun z _ u=>k.full z u)] at p; unfold bs; omega

theorem Stock.post (g : FieldG a c r d m s) (k : Stock a c d m P) (l : m≤i) (u : i<r) :
    Post a c (d+2) m i (cut a c P (a+i)) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  refine ⟨k.front.cutAt (by omega),?_,?_⟩
  · intro j h; rw [topMove (by omega) h,and_iff_right (k.full j h)]
  intro z b p; have := p.2; unfold D at this; omega

end
end EvenG

-- GHole
namespace EvenG
open Interval Layers EvenH
noncomputable section
variable {a c r d x y b i j l k t v z n m s q u w p : Nat} {P Q : Board}
theorem early (g : FieldG a c r d m s) (k : Stock a c d m P) (h : i+m<d+2) :
    baseWin a c d m (cut a c P (a+i)) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  refine ⟨d+1,by omega,(late g (k.front.cutAt (by omega)) (by omega)
    (by omega)).mpr ⟨?_,?_⟩⟩
  · have b := popDrop (P:=T a P) (Q:=T a (cut a c P (a+i))) (Nat.zero_le _)
      (show i<d+1 by omega) (k.full i (by omega)) (fun z _ u=>topMove (by omega) (by omega))
    rw [popfull (P:=T a P) (fun z _ u=>k.full z (by omega))] at b; unfold bs; omega
  unfold cs
  rw [pop0 (by intro j l u p; have := p.2; unfold D at this; omega)]

theorem earlyEven (g : FieldG a c r d m s) (k : Stock a c d m P)
    (l : d+2≤m+i) (h : i≤d) (v : i%2=0) : baseWin a c d m (cut a c P (a+i)) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have p := k.post g (i:=i) (by omega) (by omega)
  refine ⟨i+1,by omega,(late g (P:=cut a c P (a+i)) p.front (by omega) (by omega)).mpr ⟨?_,?_⟩⟩
  · rw [p.count (by omega),ite_eq_left (show i<i+1 by omega)]; omega
  unfold cs
  rw [Gap.intervalPop (fun _=> True) _ (b:=i+1+1-c) (d:=i) (by omega) (by omega) ?_,
    popfull (by intros; trivial)]
  · omega
  intro j w u
  rw [true_and]
  exact ⟨fun t=>⟨w,p.bound (by omega) t⟩,fun t=>⟨k.stock j (by omega) (.inl (by omega)),by unfold D; omega⟩⟩


structure Hole (a c r d m i : Nat) (P : Board) extends Post a c (d+2) m i P where
  floor : d+2≤m+i
  up : i<r
  valid : i%2=1 ∨ d<i
  stock : ∀ j, j<min i d → (1≤j ∨ d=2*m) → C a P j

theorem Hole.view (g : F a c r d m s) (f : Hole a c r d m i P) : ReadyG a c r d m P := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have := f.floor
  exact ⟨f.front,fun _ l=>(f.atB _ (by omega)).mpr (by omega),
    fun _=>f.toPost.top f.up⟩

theorem Hole.sizeC (g : F a c r d m s) (f : Hole a c r d m i P)
    (l : 1≤b ∨ d=2*m) (u : v≤a) (w : v≤d ∨ i≤d) :
    cs a P b v=min v i-b := by
  have := g.eq; have := g.big; have := f.up
  unfold cs
  rw [Gap.intervalPop (fun _=>True) _ (b:=b) (d:=min v i)
    (by omega) (by omega) ?_,popfull (by intros; trivial)]
  intro j t h; rw [true_and]
  exact ⟨fun p=>by have := f.toPost.bound (by omega) p; omega,
    fun z=>f.stock _ (by omega) (by omega)⟩

end
end EvenG

-- GHoleNext
namespace EvenG
open Interval Layers EvenH
noncomputable section
variable {a c r d x y b i j l k t v z n m s q u w p : Nat} {P Q : Board}

theorem Hole.noA (g : F a c r d m s) (f : Hole a c r d m i P) :
    ¬baseWin a c d m P := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have := f.floor; have := f.up; have := f.valid
  rintro ⟨x,l,p⟩
  rcases (chooseA g (f.view g) l).mp p with ⟨_,k,_⟩|⟨_,b,k⟩|⟨h,u,k,t⟩
  · rw [f.toPost.count (by omega),ite_eq_left (by omega)] at k; omega
  · rw [f.sizeC g (.inr b) (by omega) (by omega)] at k; omega
  rw [f.toPost.count (by omega)] at k
  split at k
  · rw [f.sizeC g (by omega) (by omega) (by omega)] at t; omega
  rw [f.sizeC g (by omega) (by omega) (by omega)] at t; omega

theorem Hole.lowHit (g : F a c r d m s) (f : Hole a c r d m i P)
    (l : j<m-1) (z : T a P j) :
    baseWin a c d m (cut a c P (a+j)) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have := f.floor; have := f.up; have := f.valid
  let x := if d<i then d+1 else d
  have b : m≤x ∧ x≤d+1 ∧ j<x ∧ j≤x-m := by unfold x; split <;> omega
  refine ⟨x,by omega,(late g (f.front.cutAt (by omega)) (by omega) b.2.1).mpr ⟨?_,?_⟩⟩
  · have k := popDrop (Q:=T a (cut a c P (a+j))) (Nat.zero_le _) b.2.2.1 z
      (fun y _ u=>topMove (by omega) (by omega))
    have w := f.toPost.count (x:=x) (by omega)
    unfold bs at *; by_cases o : d<i
    · have y : x=d+1 := ite_eq_left o
      rw [ite_eq_right (by omega)] at w; omega
    have y : x=d := ite_eq_right o
    rw [ite_eq_left (by omega)] at w; omega
  unfold cs
  rw [pop0 (by intro t k w p; have := p.2; unfold D at this; omega)]

theorem Hole.next (g : F a c r d m s) (f : Hole a c r d m i P) (h : j<a) (p : T a P j) :
    baseWin a c d m (cut a c P (a+j)) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have := f.floor; have := f.up; have := f.valid
  have ne := (f.atB _ h).mp p
  by_cases y : r≤j
  · refine ⟨0,by omega,(zero g (f.front.cutAt (by omega))).mpr ?_⟩
    have z := popDrop (Q:=T a (cut a c P (a+j))) y h p
      (fun t _ b=>topMove h b)
    rw [popfull (P:=T a P) (fun z l v=>f.toPost.top f.up l v)] at z
    unfold bs; omega
  by_cases u : j<m-1
  · exact f.lowHit g u p
  refine ⟨a-2,by omega,(middleEnd g (f.front.cutAt (by omega))
    (fun _ l=>(topMove h (by omega)).mpr ⟨(f.view g).west _ l,by omega⟩)
    (fun _ k z=>(topMove h (by omega)).mpr ⟨(f.view g).east _ k (by omega),by omega⟩)).mpr ⟨?_,?_⟩⟩
  · have z := popDrop (Q:=T a (cut a c P (a+j))) (Nat.zero_le _) (show j<a-2 by omega) p
      (fun t _ b=>topMove h (by omega))
    have q := f.toPost.count (x:=a-2) (by omega)
    rw [ite_eq_left (by omega)] at q
    unfold bs at *; omega
  unfold cs
  rw [pop0 (by
    intro z b v t
    have := f.toPost.bound (j:=z) (by omega) t.1
    have := t.2; unfold D at this; omega)]

end
end EvenG

-- GCProtect
namespace EvenG
open Interval Layers EvenH
noncomputable section
variable {a c r d x y b i j l k t v z n m s q u w p : Nat} {P Q : Board}
theorem protectCell (g : FieldG a c r d m s) (f : Full a c d P)
    (p : C a P j) (l : m≤x) (h : x≤d+1) (u : x-m≤j) (v : j<x)
    (b : bs a P 0 x%2=0) (e : cs a P (x-m) x%2=1) :
    baseWin a c d m (cut a c P (2*a+j)) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have y : bs a (cut a c P (2*a+j)) 0 x=bs a P 0 x :=
    popEq (fun y _ z=>skipC (by omega) (by omega))
  have z : cs a (cut a c P (2*a+j)) (x-m) x+1=cs a P (x-m) x := by
    apply popDrop u v p
    intro y _ k; exact and_congr_right fun _=>by unfold D; omega
  refine ⟨x,by omega,(late g (f.cutAt (by omega)) (by omega) h).mpr ⟨by omega,?_⟩⟩
  rw [show x+1-c=x-m by omega]; omega


theorem coverPoint (g : F a c r d m s) (f : Full a c d P)
    (b : ∀ j, j<k → T a P j) (u : ∀ j, 1≤j → j<k → C a P j)
    (l : m+1≤k) (h : k≤d) (e : k%2=0) (z : 1≤j) (w : j<k) :
    baseWin a c d m (cut a c P (2*a+j)) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  let x := max (m+1) (j+1+(j+1)%2)
  have p : x≤k ∧ j<x ∧ x-m≤j ∧ x%2=0 ∧ m+1≤x := by
    unfold x; omega
  refine protectCell g f (u j z w) (x:=x) (by omega) (by omega) (by omega) (by omega) ?_ ?_
  · unfold bs; rw [popfull (fun _ _ v=>b _ (by omega))]; omega
  unfold cs; rw [popfull (fun _ l v=>u _ (by omega) (by omega))]; omega

theorem edgeGuard (g : F a c r d m s) (e : d=2*m) (f : ReadyG a c r d m P)
    (u : ∀ j, j<m-1 → C a P j) :
    baseWin a c d m (cut a c P (2*a)) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have w : ReadyG a c r d m (cut a c P (2*a)) :=
    ⟨f.full.cutAt (by omega),fun _ l=>(skipC (by omega) (by omega)).mpr (f.west _ l),
     fun _ l k=>(skipC (by omega) k).mpr (f.east _ l k)⟩
  refine ⟨m-1,by omega,(w.edge g e).mpr ?_⟩
  have q : cs a (cut a c P (2*a)) 0 (m-1)+1=cs a P 0 (m-1) :=
    popDrop (x:=0) (by omega) (by omega) (u _ (by omega))
      (fun _ _ v=>and_congr_right fun _=>by unfold D; omega)
  unfold cs at *
  rw [popfull (P:=C a P) (fun _ _ h=>u _ h)] at q; omega

end
end EvenG

-- GHoleCheck
namespace EvenG
open Interval Layers EvenH
noncomputable section
variable {a c r d x y b i j l k t v z n m s q u w p : Nat} {P Q : Board}

theorem Hole.protect (g : F a c r d m s) (f : Hole a c r d m i P)
    (l : j<min i d) (v : 1≤j ∨ d=2*m) (p : C a P j) :
    baseWin a c d m (cut a c P (2*a+j)) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have := f.floor; have := f.up; have := f.valid
  by_cases y : j=0
  · subst j
    exact edgeGuard g (by omega) (f.view g) (fun _ z=>f.stock _ (by omega) (by omega))
  by_cases last : j+1=i
  · refine protectCell g f.front p (x:=i+2) (by omega) (by omega) (by omega) (by omega) ?_ ?_
    · rw [f.toPost.count (by omega),ite_eq_left (by omega)]; omega
    rw [f.sizeC g (by omega) (by omega) (by omega)]; omega
  let b := min (i-i%2) d
  have bound : m+1≤b ∧ b≤d ∧ b≤i ∧ b%2=0 ∧ j<b := by unfold b; omega
  refine coverPoint (k:=b) g f.front (fun _ l=>(f.atB _ (by omega)).mpr (by omega))
    (fun _ z l=>f.stock _ (by omega) (.inl z)) (by omega) (by omega)
    (by omega) (by omega) (by omega)

end
end EvenG

-- GHoleFree
namespace EvenG
open Interval Layers EvenH
noncomputable section
variable {a c r d x y b i j l k t v z n m s q u w p : Nat} {P Q : Board}

theorem Stock.hit (g : F a c r d m s) (k : Stock a c d m P)
    (l : d+2≤m+i) (u : i<r) (v : i%2=1 ∨ d<i) :
    Hole a c r d m i (cut a c P (a+i)) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  refine ⟨k.post g (by omega) u,l,u,v,?_⟩
  intro j h e
  exact ⟨k.stock _ (by omega) e,by unfold D; omega⟩

theorem baseWin.blocks (z : baseWin a c d m P) : ¬lost a c d m P := by
  obtain ⟨x,_,p⟩ := z; exact fun h=>(recursion.mp h).2 ⟨_,p⟩

theorem Hole.free (g : F a c r d m s) (f : Hole a c r d m i P)
    (p : win a c d m P x) :
    (x=2*a ∧ d≠2*m) ∨ 2*a+min i d≤x := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have := f.floor; have := f.up; have := f.valid
  by_cases h : x<a
  · exact False.elim (f.noA g ⟨_,h,p⟩)
  by_cases k : x<2*a
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt h)
    exact False.elim ((f.next g (by omega) p.1).blocks p.2)
  by_cases u : 2*a+min i d≤x
  · exact .inr u
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt k)
  by_cases y : 1≤j ∨ d=2*m
  · exact False.elim ((f.protect g (by omega) y p.1).blocks p.2)
  omega

theorem Hole.step (g : F a c r d m s) (f : Hole a c r d m i P)
    (l : x=2*a ∧ d≠2*m ∨ 2*a+min i d≤x) :
    Hole a c r d m i (cut a c P x) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have := f.floor; have := f.up; have := f.valid
  refine ⟨f.toPost.stay (by omega),f.floor,f.up,f.valid,?_⟩
  intro j h w; exact ⟨f.stock _ h w,by unfold D; omega⟩

end
end EvenG

-- GBClear
namespace EvenG
open Interval Layers EvenH
noncomputable section
variable {a c r d x y b i j l k t v z n m s q u w p : Nat} {P Q : Board}

def available (a d i z : Nat) := z=2*a ∨ 2*a+min i d≤z ∧ z<3*a

theorem fixedZero (g : F a c r d m s) (u : i<r) (e : d=2*m) :
    Clearing a c (bell d m) (Hole a c r d m i)
      (span (2*a+min i d) (3*a+min i d)) (span (3*a+min i d) (3*a+i)) (3*a+i) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro x h; unfold span at h; omega
  · intro x y h t; unfold span at h; unfold D at t; omega
  · intro x y h t; unfold span at h t; unfold D; omega
  · intro Q f; exact flag g f.front
  · intro Q f x w
    have := f.free g w; have := f.toPost.size _ w.1
    unfold span; omega
  · intro Q f x h _; unfold span at h; exact f.step g (by omega)
  intro Q f z h p; unfold span at h
  refine ⟨2*a+min i d,⟨by omega,by omega⟩,
    f.front.2.2 _ p _ (.inr (by omega)) (by unfold D; omega),?_⟩
  intro y v; unfold span at v; unfold D; omega

theorem freeZero (g : F a c r d m s) (u : i<r) (e : d≠2*m) :
    Clearing a c (bell d m) (Hole a c r d m i)
      (available a d i) (span (3*a) (3*a+i)) (3*a+i) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro x h; unfold available span at h; omega
  · intro x y h t; unfold available span at h; unfold D at t; omega
  · intro x y h t; unfold span at h; unfold available at t; unfold D; omega
  · intro Q f; exact flag g f.front
  · intro Q f x w
    have := f.free g w; have := f.toPost.size _ w.1
    unfold available span; omega
  · intro Q f x h _; unfold available span at h; exact f.step g (by omega)
  intro Q f z h p; unfold span at h
  refine ⟨2*a,.inl rfl,f.front.2.2 _ p _ (.inr (by omega)) (by unfold D; omega),?_⟩
  intro y v; unfold span at v; unfold D; omega

theorem tallyFree (g : F a c r d m s) (h : 0<i) :
    tally (3*a+i) (available a d i) P=bit P (2*a)+pop P (2*a+min i d) (3*a) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  unfold Interval.tally
  rw [Gap.add _ (j:=2*a+1) (by omega) (by omega)]
  congr 1
  · rw [←bitPop]
    apply Gap.intervalPop _ _ (by omega) (by omega)
    intro z l u; unfold available
    exact ⟨fun p=>⟨p.2,by have := p.1; omega⟩,fun p=>⟨by have := p.2; omega,p.1⟩⟩
  apply Gap.intervalPop _ _ (by omega) (by omega)
  intro z l u; unfold available
  exact ⟨fun p=>⟨p.2,by have := p.1; omega⟩,fun p=>⟨.inr p.2,p.1⟩⟩

end
end EvenG

-- GBWindow
namespace EvenG
open Interval Layers EvenH
noncomputable section
variable {a c r d x y b i j l k t v z n m s q u w p : Nat} {P Q : Board}
theorem edgeWindow (g : FieldG a c r d m s) (k : Stock a c d m P)
    (e : d=2*m) (v : d+2≤m+i) (u : i<r) (z : i%2=1 ∨ d<i) :
    win a c d m P (a+i) ↔
    (cs a P (min i d) i + ds a P (i-m) (min i d))%2=0 ∧
    ds a P (max (i-m) (min i d)) i%2=0 := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have f := k.hit g v u z
  rw [win,goodAt,and_iff_right (show P (a+i) from k.full i (by omega)),
    (fixedZero g u e).loss f ⟨_,f.toPost.size⟩,tallySpan _ (by omega),tallySpan _ (by omega),Gap.add _ (j:=3*a) (by omega) (by omega)]
  unfold cs ds C E3
  rw [←offsetPop,←offsetPop,←offsetPop,
    Gap.intervalPop P (cut a c P (a+i)) (show 2*a+min i d≤2*a+min i d by omega)
      (show 2*a+i≤3*a by omega) (by
        intro y l h; exact and_congr_right fun _=>by unfold D; omega),
    Gap.intervalPop P (cut a c P (a+i)) (show 3*a≤3*a+(i-m) by omega)
      (show 3*a+min i d≤3*a+min i d by omega) (by
        intro y l h; exact and_congr_right fun _=>by unfold D; omega),
    Gap.intervalPop P (cut a c P (a+i)) (show 3*a+min i d≤3*a+max (i-m) (min i d) by omega)
      (show 3*a+i≤3*a+i by omega) (by
        intro y l h; exact and_congr_right fun _=>by unfold D; omega)]


theorem standardWindow (g : F a c r d m s) (k : Stock a c d m P)
    (e : d≠2*m) (v : d+2≤m+i) (u : i<r) (z : i%2=1 ∨ d<i) :
    win a c d m P (a+i) ↔
    (bit P (2*a)+cs a P (min i d) i)%2=0 ∧ ds a P (i-m) i%2=0 := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have f := k.hit g v u z
  have y : bit (cut a c P (a+i)) (2*a)=bit P (2*a) := by
    have j : cut a c P (a+i) (2*a) ↔ P (2*a) := ⟨fun t=>t.1, fun t=>⟨t,by unfold D; omega⟩⟩
    by_cases s : P (2*a)
    · exact (bit1 (j.mpr s)).trans (bit1 s).symm
    exact (bit0 (mt j.mp s)).trans (bit0 s).symm
  rw [win,goodAt,and_iff_right (show P (a+i) from k.full i (by omega)),
    (freeZero g u e).loss f ⟨_,f.toPost.size⟩,tallyFree g (by omega),tallySpan _ (by omega),y]
  unfold cs ds C E3
  rw [←offsetPop,←offsetPop,
    Gap.intervalPop P (cut a c P (a+i)) (show 2*a+min i d≤2*a+min i d by omega)
      (show 2*a+i≤3*a by omega) (by
        intro y l h; exact and_congr_right fun _=>by unfold D; omega),
    Gap.intervalPop P (cut a c P (a+i)) (show 3*a≤3*a+(i-m) by omega)
      (show 3*a+i≤3*a+i by omega) (by
        intro y l h; exact and_congr_right fun _=>by unfold D; omega)]

end
end EvenG

-- GListB
namespace EvenG
open Interval Layers EvenH
noncomputable section
variable {a c r d x y b i j l k t v z n m s q u w p : Nat} {P Q : Board}

def selectB (a r d m : Nat) (P : Board) (i : Nat) :=
  d+2≤m+i ∧ i<r ∧ (i%2=1 ∨ d<i) ∧
  (if d=2*m then
    (cs a P (min i d) i + ds a P (i-m) (min i d))%2=0 ∧
    ds a P (max (i-m) (min i d)) i%2=0
  else (bit P (2*a)+cs a P (min i d) i)%2=0 ∧ ds a P (i-m) i%2=0)

theorem listB (g : F a c r d m s) (k : Stock a c d m P) (h : i<a) :
    win a c d m P (a+i) ↔ selectB a r d m P i := by
  by_cases w : d+2≤m+i ∧ i<r ∧ (i%2=1 ∨ d<i)
  · rw [selectB,and_iff_right w.1,and_iff_right w.2.1,and_iff_right w.2.2]
    split
    · exact edgeWindow g k ‹_› w.1 w.2.1 w.2.2
    exact standardWindow g k ‹_› w.1 w.2.1 w.2.2
  refine iff_of_false (fun v=>?_ ) (fun q=>w ⟨q.1,q.2.1,q.2.2.1⟩)
  by_cases l : r≤i
  · exact (k.tail g l h).blocks v.2
  by_cases u : i+m<d+2
  · exact (early g k u).blocks v.2
  exact (earlyEven g k (i:=i) (by omega) (by omega) (by omega)).blocks v.2

#print axioms listB
end
end EvenG

-- BothB
namespace EvenG
open Interval Layers EvenH
noncomputable section
variable {a c r d x y b i j l k t v z n m s q u w p : Nat} {P Q : Board}

theorem bothB (g : F a c r d m s) (k : Stock a c d m P) (h : x<2*a) :
    win a c d m P x ↔
      (x=a-2 ∧ cs a P (r-2) (a-2)%2=0) ∨
      (∃ i, x=a+i ∧ selectB a r d m P i) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  by_cases w : x<a
  · rw [k.check g w,or_iff_left (by rintro ⟨i,e,_⟩; omega)]
  rw [or_iff_right (fun y=>by have := y.1; omega)]
  constructor
  · intro q
    exact ⟨x-a,by omega,(EvenG.listB g k (i:=x-a) (by omega)).mp
      (by rw [show a+(x-a)=x by omega]; exact q)⟩
  rintro ⟨i,rfl,p⟩
  exact (EvenG.listB g k (by omega)).mpr p

theorem Dcount (_g : F a c r d m s) (P : Board) (l u : Nat) :
    ds a (reduced a c d P) l u=pop P (8*a-2*c+3*a+l) (8*a-2*c+3*a+u) := by
  rw [offsetPop]
  unfold ds E3; apply popEq
  intro z _ _
  unfold reduced slide
  rw [and_iff_right (show inner a d (3*a+z) from .inr (by omega)),Nat.add_assoc]

theorem zeroCount (_g : F a c r d m s) (P : Board) :
    bit (reduced a c d P) (2*a)=pop P (8*a-2*c+2*a) (8*a-2*c+2*a+1) := by
  rw [bitPop]
  have j : reduced a c d P (2*a) ↔ P (8*a-2*c+2*a) :=
    ⟨fun y=>y.2,fun y=>⟨.inr (by omega),y⟩⟩
  by_cases h : P (8*a-2*c+2*a)
  · exact (bit1 (j.mpr h)).trans (bit1 h).symm
  exact (bit0 (mt j.mp h)).trans (bit0 h).symm

end
end EvenG

end Twenty
