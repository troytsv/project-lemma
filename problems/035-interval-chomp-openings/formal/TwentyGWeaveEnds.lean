import TwentyGYEnd
namespace Twenty
open _root_.EvenH
-- GWeave
namespace EvenG
open Interval Layers EvenH
noncomputable section
variable {a c r d x y b i j l k t v z n m s q u w p : Nat} {P Q : Board}

/-- After a short move the two remaining upper intervals can be
    shortened in pairs. Their left endpoints identify the two cases. -/
def limits (d m t v w : Nat) :=
  (t=1 ∨ 2≤t ∧ t%2=0) ∧ t≤v ∧ v<w ∧ w≤m ∧ v%2=t%2 ∧ (w-v)%2=1 ∧
    (d=2*m → v<m-1)

def ends (a m w : Nat) (P : Board) :=
  (w=m ∧ P (a-3) ∧ P (a-2) ∧ P (a-1)) ∨
  (w=m-2 ∧ P (a-3) ∧ ¬P (a-2) ∧ ¬P (a-1)) ∨
  (w=m-1 ∧ P (a-3) ∧ P (a-2) ∧ ¬P (a-1)) ∨
  (w=m-3 ∧ ¬P (a-3) ∧ (P (a-2) ↔ P (a-1)))

def strip (r t v w j : Nat) := (1-t%2≤j ∧ j<t) ∨ (r+v≤j ∧ j<r+w)

structure Weave (a c r d m t v w : Nat) (P : Board) : Prop where
  row : GRow a c d P
  small : ∀ z, P z → z<2*a
  size : limits d m t v w
  bands : ∀ j, j<a → (T a P j ↔ strip r t v w j)
  last : ends a m w P
  botEq : bot a P%2=t%2

def fabric (a c r d m : Nat) (P : Board) := ∃ t v w, Weave a c r d m t v w P

theorem Weave.lane (g : F a c r d m s) (b : Weave a c r d m t v w P) :
    Lane a c r d m t P := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have u := b.size; unfold limits at u
  refine ⟨b.row,b.small,by omega,?_⟩
  intro j h p; have y := (b.bands _ h).mp p; unfold strip at y; omega

theorem Weave.fullL (g : F a c r d m s) (b : Weave a c r d m t v w P)
    (h : x<t) : P x := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have u := b.size; unfold limits at u
  have y := (b.bands (t-1) (by omega)).mpr (.inl (by omega))
  exact b.row.2.2 _ y _ (.inl (by omega)) (by unfold D; omega)

theorem Weave.fullR (g : F a c r d m s) (b : Weave a c r d m t v w P)
    (h : v<x) (k : x≤d+1) : P x := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have u := b.size; unfold limits at u
  have y := (b.bands (r+v) (by omega)).mpr (.inr (by omega))
  exact b.row.2.2 _ y _ (.inl (by omega)) (by unfold D; omega)

theorem Weave.fence (g : F a c r d m s) (b : Weave a c r d m t v w P) :
    ∃ j, m-1≤j ∧ j<d-m ∧ v<j ∧ P j := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have u := b.size; unfold limits at u
  exact ⟨d-m-1,by omega,by omega,by omega,b.fullR g (by omega) (by omega)⟩

theorem Weave.calm (g : F a c r d m s) (b : Weave a c r d m t v w P) :
    ¬bell d m P := by
  obtain ⟨_,l,h,_,p⟩ := b.fence g
  exact shut l h p

end
end EvenG

-- GWeaveSize
namespace EvenG
open Interval Layers EvenH
noncomputable section
variable {a c r d x y b i j l k t v z n m s q u w p : Nat} {P Q : Board}
theorem gEndCount (g : F a c r d m s) (u : GRow a c d P) :
    bot a P = pop P 0 (d+2) + bit P (a-3)+bit P (a-2)+bit P (a-1) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven
  have e : pop P (d+2) (a-3)=0 := by
    apply pop0; intro z l h p
    have := u.1 _ p; unfold inner hole at this; omega
  have h : pop P (a-3) a=bit P (a-3)+bit P (a-2)+bit P (a-1) := by
    have eq : a-3+1+1+1=a := by omega
    conv => lhs; arg 3; rw [←eq]
    rw [pop,pop,pop,pop0 (by intro; omega),ite_eq_left (by omega),
      ite_eq_left (by omega),ite_eq_left (by omega)]
    rw [show a-3+1+1=a-1 by omega,show a-3+1=a-2 by omega,Nat.zero_add]
  unfold bot
  rw [Gap.add _ (j:=d+2) (by omega) (by omega),Gap.add _ (l:=d+2) (j:=a-3)
    (by omega) (by omega),e,h]
  omega


theorem Weave.ordinary (g : F a c r d m s) (b : Weave a c r d m t v w P) :
    pop P 0 (d+2)%2=1 := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have sz := b.size; unfold limits at sz
  have z := b.botEq
  rw [gEndCount g b.row] at z
  rcases b.last with ⟨f,x,y,u⟩|⟨f,x,y,u⟩|⟨f,x,y,u⟩|⟨f,x,y⟩
  · rw [bit1 x,bit1 y,bit1 u] at z; omega
  · rw [bit1 x,bit0 y,bit0 u] at z; omega
  · rw [bit1 x,bit1 y,bit0 u] at z; omega
  by_cases h : P (a-2)
  · rw [bit0 x,bit1 h,bit1 (y.mp h)] at z; omega
  rw [bit0 x,bit0 h,bit0 (mt y.mpr h)] at z; omega

theorem Weave.isolated (g : F a c r d m s) (b : Weave a c r d m t v w P) :
    pop P t (v+1)%2=0 := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have sz := b.size; unfold limits at sz
  have h := b.ordinary g
  rw [Gap.add _ (j:=t) (by omega) (by omega),
    Gap.add _ (l:=t) (j:=v+1) (by omega) (by omega),
    popfull (l:=0) (fun _ _ l=>b.fullL g l),
    popfull (l:=v+1) (fun _ l u=>b.fullR g (by omega) (by omega))] at h
  omega

theorem Weave.mark (g : F a c r d m s) (b : Weave a c r d m t v w P) (e : d=2*m) :
    bell d m (cut a c P (m-1)) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have sz := b.size; unfold limits at sz
  have h := b.ordinary g
  rw [Gap.add _ (j:=m-1) (by omega) (by omega),
    popfull (l:=m-1) (fun _ l u=>b.fullR g (by omega) (by omega))] at h
  refine ⟨?_,?_,?_,?_⟩
  · rw [popEq (Q:=P) (fun _ _ l=>before l)]; omega
  · intro j l u p; exact p.2 (.inl (by omega))
  · rw [popfull (fun _ l u=>show cut a c P (m-1) _ from
      ⟨b.fullR g (by omega) (by omega),by unfold D; omega⟩)]; omega
  exact ⟨b.fullR g (by omega) (by omega),by unfold D; omega⟩

end
end EvenG

-- GWeavePair
namespace EvenG
open Interval Layers EvenH
noncomputable section
variable {a c r d x y b i j l k t v z n m s q u w p : Nat} {P Q : Board}

def returnTo (a c r d m : Nat) (P : Board) (x : Nat) :=
  ∃ y, cut a c P x y ∧ fabric a c r d m (duo a c P x y)

theorem Weave.paired (_g : F a c r d m s) (b : Weave a c r d m t v w P)
    (h : x<a) (p : P x) (l : y<a) (q : P y) (z : y≠x)
    (e : limits d m i j k) (a0 : t%2=i%2)
    (eq : ∀ u, u<a → (strip r t v w u ∧ ¬D a c x (a+u) ∧ ¬D a c y (a+u) ↔ strip r i j k u))
    (en : ends a m k (duo a c P x y)) :
    returnTo a c r d m P x := by
  have q' := (hkeep (c:=c) h l).mpr ⟨q,z⟩
  refine ⟨y,q',i,j,k,b.row.cutAt (by omega) |>.cutAt (by omega),
    fun _ p=>b.small _ p.1.1,e,?_,en,?_⟩
  · intro u l
    change (T a P u ∧ ¬D a c x (a+u)) ∧ ¬D a c y (a+u) ↔ _
    rw [b.bands u l,and_assoc]; exact eq u l
  have := bd h p c; have := bd l q' c; have := b.botEq
  unfold duo; omega

theorem untouched (g : F a c r d m s) (e : ends a m w P)
    (l : x≤d+1) (u : y≤d+1) : ends a m w (duo a c P x y) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have k (i) (p : a-3≤i) (q : i<a) : duo a c P x y i ↔ P i :=
    ⟨fun h=>h.1.1,fun t=>⟨⟨t,by unfold D; omega⟩,by unfold D; omega⟩⟩
  unfold ends
  rw [k _ (by omega) (by omega),k _ (by omega) (by omega),k _ (by omega) (by omega)]
  exact e

theorem Weave.idle (g : F a c r d m s) (b : Weave a c r d m t v w P)
    (q : P x) (l : t≤x) (u : x≤v) : returnTo a c r d m P x := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have sz := b.size; unfold limits at sz
  obtain ⟨y,h,k,p,n⟩ := popOther l (by show x<v+1; omega) q (b.isolated g)
  refine b.paired g (by omega) q (by omega) p n b.size rfl ?_
    (untouched g b.last (by omega) (by omega))
  intro j h
  unfold strip D; omega

end
end EvenG

-- GWeaveTop
namespace EvenG
open Interval Layers EvenH
noncomputable section
variable {a c r d x y b i j l k t v z n m s q u w p : Nat} {P Q : Board}

theorem Weave.counts (g : F a c r d m s) (b : Weave a c r d m t v w P) :
    low a r P%2=1 ∧ high a r P%2=1 := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have sz := b.size; unfold limits at sz
  have l : low a r P=t-(1-t%2) := by
    have z : low a r P=pop (fun _=>True) (1-t%2) t := by
      apply Gap.intervalPop _ _ (by omega) (by omega)
      intro j h k; rw [b.bands _ (by omega)]; unfold strip
      simp only [true_and]; omega
    rw [z,popfull (fun _ _ _=>True.intro)]
  have h : high a r P=(r+w)-(r+v) := by
    have z : high a r P=pop (fun _=>True) (r+v) (r+w) := by
      apply Gap.intervalPop _ _ (by omega) (by omega)
      intro j h k; rw [b.bands _ k]; unfold strip
      simp only [true_and]; omega
    rw [z,popfull (fun _ _ _=>True.intro)]
  omega

theorem Weave.topPair (g : F a c r d m s) (b : Weave a c r d m t v w P)
    (h : t%2=0) (l : x<r) (k : r≤y) (u : y<a) (p : T a P x) (q : T a P y) :
    lost a c d m (duo a c P (a+x) (a+y)) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have := b.counts g; have := b.botEq
  have := ld (c:=c) g.toRange l p
  have q' := (topMove (c:=c) (P:=P) (x:=x) (by omega) u).mpr ⟨q,by omega⟩
  have := hd (c:=c) g.toRange k u q'
  refine laneEven g (((b.lane g).smallStep _).smallStep _) ?_ ?_
  · unfold duo; rw [guardUp g (by omega),guardUp g (by omega)]; exact b.calm g
  unfold even duo; rw [intact,intact]; omega

theorem Weave.westUp (g : F a c r d m s) (b : Weave a c r d m t v w P)
    (h : t=1) (k : r≤y) (u : y<a) (q : T a P y) :
    win a c d m (cut a c P (a+y)) 0 := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have sz := b.size; unfold limits at sz
  have := b.counts g; have := b.botEq; have := hd (c:=c) g.toRange k u q
  refine west g ((b.lane g).smallStep _) ((before (by omega)).mpr (b.fullL g (by omega)))
    (by rw [intact]; omega) (by omega) ?_
  obtain ⟨j,l,v,_,p⟩ := b.fence g
  exact shut l v ⟨(before (by omega)).mpr p,by unfold D; omega⟩

end
end EvenG

-- GWeaveUp
namespace EvenG
open Interval Layers EvenH
noncomputable section
variable {a c r d x y b i j l k t v z n m s q u w p : Nat} {P Q : Board}

theorem Weave.noUpper (g : F a c r d m s) (b : Weave a c r d m t v w P)
    (h : a≤x) (p : win a c d m P x) : False := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have sz := b.size; unfold limits at sz
  have := b.small _ p.1
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
  have u : j<a := by omega
  have e := (recursion.mp p.2).2
  apply e
  have z := b.counts g; have := b.botEq
  by_cases l : j<r
  · by_cases b1 : t=1
    · have := ld (c:=c) g.toRange l (show T a P j from p.1)
      exact ⟨_,east g ((b.lane g).smallStep _) ((before (by omega)).mpr
        (b.fullR g (by omega) (by omega))) (by rw [intact]; omega) (by omega)⟩
    obtain ⟨i,k,n,q⟩ := popPoint (show high a r P≠0 by omega)
    exact ⟨a+i,(topMove u n).mpr ⟨q,by omega⟩,b.topPair g (by omega) l k n p.1 q⟩
  by_cases b1 : t=1
  · exact ⟨_,b.westUp g b1 (by omega) u p.1⟩
  obtain ⟨i,k,n,q⟩ := popPoint (show low a r P≠0 by omega)
  refine ⟨a+i,(topMove u (by omega)).mpr ⟨q,by omega⟩,?_⟩
  change lost a c d m (duo a c P (a+j) (a+i))
  rw [swapped]; exact b.topPair g (by omega) n (by omega) u q p.1

theorem Weave.lowAttack (g : F a c r d m s) (b : Weave a c r d m t v w P)
    (l : x<t) (p : win a c d m P x) : returnTo a c r d m P x := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have sz := b.size; unfold limits at sz
  have e := (recursion.mp p.2).2
  have := b.botEq
  by_cases h : t=1
  · have k : x=0 := by omega
    subst x
    have a0 := (b.bands (r+v) (by omega)).mpr (.inr (by omega))
    have w := b.westUp g h (by omega) (by omega) a0
    apply False.elim; apply e
    refine ⟨a+(r+v),⟨a0,by unfold D; omega⟩,?_⟩
    change lost a c d m (duo a c P 0 (a+(r+v)))
    rw [swapped]; exact w.2
  have a0 : low a r (cut a c P x) = x-1 := by
    have eq : low a r (cut a c P x)=pop (fun _=>True) 1 x := by
      apply Gap.intervalPop _ _ (by omega) (by omega)
      intro j q z
      rw [hitLow g.toRange (by omega) z,b.bands j (by omega)]
      unfold strip; simp only [true_and]; omega
    rw [eq,popfull (fun _ _ _=>True.intro)]
  by_cases j : (x-1)%2=0
  · have := bd (a:=a) (by omega) p.1 c
    exact False.elim (e ⟨_,east g ((b.lane g).smallStep _)
      ((hkeep (by omega) (by omega)).mpr ⟨b.fullR g (by omega) (by omega),by omega⟩)
      (by omega) (by omega)⟩)
  refine b.paired g (by omega) p.1 (by omega) (b.fullL g (x:=t-1) (by omega)) (by omega)
    (i:=x) (j:=v) (k:=w) (by unfold limits; omega) (by omega) ?_
    (untouched g b.last (by omega) (by omega))
  intro j h; unfold strip D; omega

end
end EvenG

-- GWeaveParity
namespace EvenG
open Interval Layers EvenH
noncomputable section
variable {a c r d x y b i j l k t v z n m s q u w p : Nat} {P Q : Board}

theorem Weave.protect (g : F a c r d m s) (b : Weave a c r d m t v w P)
    (p : win a c d m P x) (h : x<a) :
    (d=2*m → x≠m-1) ∧ ¬bell d m (duo a c P x 0) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have sz := b.size; unfold limits at sz
  have z : d=2*m → x≠m-1 := by
    rintro e rfl; exact (recursion.mp p.2).1 (b.mark g e)
  refine ⟨z,?_⟩
  obtain ⟨j,l,u,k,q⟩ := b.fence g
  by_cases e : x=j
  · have := b.fullR g (x:=m) (by omega) (by omega)
    have a0 : 2*m<d := by omega
    by_cases w : x=m
    · exact shut (i:=m+1) (by omega) (by omega)
        ⟨⟨b.fullR g (by omega) (by omega),by unfold D; omega⟩,by unfold D; omega⟩
    exact shut (i:=m) (by omega) (by omega)
      ⟨⟨this,by unfold D; omega⟩,by unfold D; omega⟩
  exact shut l u ⟨⟨q,by unfold D; omega⟩,by unfold D; omega⟩

theorem Weave.oddRight (g : F a c r d m s) (b : Weave a c r d m t v w P)
    (l : v<x) (h : x<a) (p : win a c d m P x) : high a r (cut a c P x)%2=1 := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have sz := b.size; unfold limits at sz
  have n := b.botEq; have k := bd h p.1 c
  apply Classical.byContradiction; intro v0
  apply (recursion.mp p.2).2
  have f := (b.lane g).smallStep x
  by_cases u : t=1
  · have q : T a (cut a c P x) 0 :=
      ⟨(b.bands 0 (by omega)).mpr (.inl (by omega)),by unfold D; omega⟩
    refine ⟨a+0,q,?_⟩
    have w := (f.smallStep (a+0)).highOnly g (by
      intro j e w; have := (b.bands _ (by omega)).mp w.1.1; unfold strip at this
      exact w.2 (.inl (by omega)))
    refine armEven g w.1 (mt (guardUp g (by omega)).mp (recursion.mp p.2).1)
      (by rw [intact]; omega) ?_
    rw [w.2,(ld g.toRange (by omega) q).2]; omega
  exact ⟨_,west g f ((hkeep h (by omega)).mpr ⟨b.fullL g (by omega),by omega⟩)
    (by omega) (by omega) (b.protect g p h).2⟩

end
end EvenG

-- GWeaveRight
namespace EvenG
open Interval Layers EvenH
noncomputable section
variable {a c r d x y b i j l k t v z n m s q u w p : Nat} {P Q : Board}

theorem Weave.roll (g : F a c r d m s) (b : Weave a c r d m t v w P)
    (l : v<x) (h : x≤d+1) (p : win a c d m P x) : returnTo a c r d m P x := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have sz := b.size; unfold limits at sz
  have q := b.oddRight g l (by omega) p
  have z : high a r (cut a c P x)=pop (fun _=>True) (r+x) (r+w) := by
    apply Gap.intervalPop _ _ (by omega) (by omega)
    intro j q u; rw [hitHigh g.toRange (by omega) (by omega) q u,b.bands _ u]
    unfold strip; simp only [true_and]; omega
  rw [z,popfull (fun _ _ _=>True.intro)] at q
  have e := (b.protect g p (by omega)).1
  refine b.paired g (by omega) p.1 (by omega) (b.fullR g (x:=v+1) (by omega) (by omega))
    (by omega) (i:=t) (j:=x) (k:=w) (by unfold limits; omega) rfl ?_
    (untouched g b.last (by omega) (by omega))
  intro i h
  unfold strip D; omega

theorem Weave.tailParity (g : F a c r d m s) (b : Weave a c r d m t v w P)
    (l : a-3≤x) (h : x<a) (p : win a c d m P x) :
    (min (r+w) x-(r+v))%2=1 := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have sz := b.size; unfold limits at sz
  have q := b.oddRight g (by omega) h p
  have z : high a r (cut a c P x)=pop (fun _=>True) (r+v) (min (r+w) x) := by
    apply Gap.intervalPop _ _ (by omega) (by omega)
    intro j q u
    change (T a P j ∧ ¬D a c x (a+j)) ↔ _
    rw [b.bands _ u]
    unfold strip D; simp only [true_and]; omega
  rwa [z,popfull (fun _ _ _=>True.intro)] at q

end
end EvenG

-- GWeaveEnds
namespace EvenG
open Interval Layers EvenH
noncomputable section
variable {a c r d x y b i j l k t v z n m s q u w p : Nat} {P Q : Board}

theorem Weave.trim (g : F a c r d m s) (b : Weave a c r d m t v w P)
    (l : a-3≤x) (h : x<a) (p : P x)
    (h' : y<a) (q : P y) (e : y≠x)
    (eq : r+k=min (r+w) (min x y)) (size : limits d m t v k)
    (ends1 : ends a m k (duo a c P x y)) : returnTo a c r d m P x := by
  have := g.len; have := g.eq; have := g.width; have := g.big; have := g.step
  have := b.size.2.1; have := b.size.2.2.1; have := b.size.2.2.2.1
  refine b.paired g h p h' q e size rfl ?_ ends1
  intro j u; unfold strip D; omega

theorem trimData (g : F a c r d m s) (sz : limits d m t v w)
    (lo : a-3≤x) (hi : x<r+w) (z : (min (r+w) x-(r+v))%2=1) :
    x+2=r+w ∧ limits d m t v (w-2) := by
  have := g.eq; have := g.step
  obtain ⟨h,l,v0,u,o,p0,u1⟩ := sz
  rw [Nat.min_eq_right (by omega)] at z
  have eq : x+2=r+w := by omega
  exact ⟨eq,h,l,by omega,by omega,o,by omega,u1⟩

theorem Weave.trimEnd (g : F a c r d m s) (b : Weave a c r d m t v w P)
    (l : a-3≤x) (h : x<a) (p : win a c d m P x) : returnTo a c r d m P x := by
  have := g.eq; have := g.big; have := g.width; have := g.step
  have z := b.tailParity g l h p
  have u := p.1
  rcases b.last with ⟨w0,a0,a1,a2⟩|⟨w0,a0,a1,a2⟩|⟨w0,a0,a1,a2⟩|⟨w0,a0,y⟩
  · obtain ⟨eq,sz⟩ := trimData g b.size l (by omega) z
    have := show x=a-2 by omega
    rw [w0] at sz
    refine b.trim g l h u (by omega) a2 (by omega) (k:=m-2) (by omega)
      sz (.inr (.inl ⟨rfl,?_,?_,?_⟩))
    · exact ⟨⟨a0,by unfold D; omega⟩,by unfold D; omega⟩
    · exact fun q=>q.1.2 (.inl (by omega))
    exact fun q=>q.2 (.inl rfl)
  · have t0 : x≠a-2 := by rintro rfl; contradiction
    have t1 : x≠a-1 := by rintro rfl; contradiction
    have := (trimData g b.size l (by omega) z).1; omega
  · have t1 : x≠a-1 := by rintro rfl; contradiction
    obtain ⟨eq,sz⟩ := trimData g b.size l (by omega) z
    have := show x=a-3 by omega
    rw [show w-2=m-3 by omega] at sz
    refine b.trim g l h u (by omega) a1 (by omega) (k:=m-3) (by omega)
      sz (.inr (.inr (.inr ⟨rfl,?_,?_⟩)))
    · exact fun q=>q.1.2 (.inl (by omega))
    exact ⟨fun q=>False.elim (q.2 (.inl rfl)),fun q=>False.elim (a2 q.1.1)⟩
  have t0 : x≠a-3 := by rintro rfl; contradiction
  obtain ⟨j,q,u0⟩ : ∃ j, P j ∧ ((x=a-2 ∧ j=a-1) ∨ (x=a-1 ∧ j=a-2)) := by
    by_cases e : x=a-2
    · subst x; exact ⟨_,y.mp u,.inl ⟨rfl,rfl⟩⟩
    have w : x=a-1 := by omega
    subst x; exact ⟨_,y.mpr u,.inr ⟨rfl,rfl⟩⟩
  refine b.trim g l h u (by omega) q (by omega) (by omega) b.size
    (.inr (.inr (.inr ⟨w0,fun v=>a0 v.1.1,?_⟩)))
  constructor
  · intro p
    rcases u0 with ⟨e,_⟩|⟨_,e⟩
    · exact False.elim (p.1.2 (.inl e))
    exact False.elim (p.2 (.inl e))
  intro p
  rcases u0 with ⟨_,e⟩|⟨e,_⟩
  · exact False.elim (p.2 (.inl e))
  exact False.elim (p.1.2 (.inl e))

end
end EvenG

end Twenty
