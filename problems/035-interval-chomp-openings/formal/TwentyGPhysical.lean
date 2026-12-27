import TwentyGWeaveEnds
namespace Twenty
open _root_.EvenH
-- GShort
namespace EvenG
open Interval Layers EvenH
noncomputable section
variable {a c r d x y b i j l k t v z n m s q u w p : Nat} {P Q : Board}

theorem fabricLoss (g : F a c r d m s) (h : fabric a c r d m P) :
    lost a c d m P := by
  obtain ⟨t,v,w,b⟩ := h
  refine closeFamily (I:=fabric a c r d m) ⟨t,v,w,b⟩ ⟨_,b.small⟩ ?_ ?_
  · rintro Q ⟨_,_,_,f⟩; exact f.calm g
  rintro Q ⟨t,v,w,f⟩ x p
  by_cases h : a≤x
  · exact False.elim (f.noUpper g h p)
  by_cases l : x<t
  · exact f.lowAttack g l p
  by_cases k : x≤v
  · exact f.idle g p.1 (by omega) k
  rcases f.row.1 x p.1 with low|high
  · exact f.roll g (by omega) (by omega) p
  exact f.trimEnd g high (by omega) p

theorem shortLoss (g : F a c r d m s) (l : 1≤i) (u : i<m) (e : d=2*m → i<m-1)
    (f : GRow a c d P) (k : ∀ z, P z → z<2*a)
    (h : bot a P%2=0) (b : ∀ j, j<a → (T a P j ↔ 1≤j ∧ j<i ∨ r+i≤j))
    (en : ends a m m P) (q : P (d-m-1)) :
    lost a c d m P := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  by_cases v : i%2=0
  · refine fabricLoss g ⟨i,i,m,f,k,by unfold limits; omega,?_,en,by omega⟩
    intro j h
    rw [b _ h]; unfold strip; omega
  have y : Lane a c r d m i P := ⟨f,k,u,by
    intro j k p; have := (b j k).mp p; omega⟩
  refine laneEven g y (shut (by omega) (by omega) q) ⟨h,?_,?_⟩
  · have s0 : low a r P=pop (fun _=>True) 1 i := by
      apply Gap.intervalPop _ _ (by omega) (by omega)
      intro j _ k; rw [b _ (by omega)]; simp only [true_and]; omega
    rw [s0,popfull (fun _ _ _=>True.intro)]; omega
  have s0 : high a r P=pop (fun _=>True) (r+i) a := by
    apply Gap.intervalPop _ _ (by omega) (by omega)
    intro j l k; rw [b _ k]; simp only [true_and]; omega
  rw [s0,popfull (fun _ _ _=>True.intro)]; omega

#print axioms fabricLoss

end
end EvenG

-- GImmediate
namespace EvenG
open Interval Layers EvenH
noncomputable section
variable {a c r d x y b i j l k t v z n m s q u w p : Nat} {P Q : Board}

theorem tipsFull (_g : F a c r d m s) (f : Full a c d P) (l : a-3≤x) (h : x<a) :
    P x := by
  exact f.2.1 _ h (.inr l)

theorem shortPair (g : F a c r d m s) (f : Full a c d P) (l : 1≤i) (u : i<m)
    (e : d=2*m → i<m-1) (v : ∀ j, j<i → T a P j)
    (w : ∀ j, r+i≤j → j<a → T a P j) :
    win a c d m (cut a c P i) a := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have z := anyHead g f (i:=i) (by omega)
  refine ⟨⟨v 0 l,by unfold D; omega⟩,shortLoss g l u e
    (((row f).cutAt (by omega)).cutAt (by omega)) ?_ ?_ ?_ ?_ ?_⟩
  · intro y p; have := p.1.2; have := p.2; unfold D at *; omega
  · exact (congrArg (fun n=>n%2) (intact (a:=a) (P:=cut a c P i) 0 c)).trans z.2.1
  · intro j h
    refine ⟨fun p=>?_,fun t=>?_⟩
    · have := p.1.2; have := p.2; unfold D at *; omega
    refine ⟨⟨?_,by unfold D; omega⟩,by unfold D; omega⟩
    exact t.elim (fun q=>v _ q.2) (fun q=>w _ q h)
  · have y (k) (h1 : a-3≤k) (h2 : k<a) := (before (a:=a) (c:=c)
        (P:=cut a c P i) h2).mpr ((hkeep (by omega) h2).mpr ⟨tipsFull g f h1 h2,by omega⟩)
    exact .inl ⟨rfl,y _ (by omega) (by omega),y _ (by omega) (by omega),y _ (by omega) (by omega)⟩
  exact (before (by omega)).mpr
    ⟨headA g f (by omega),by unfold D; omega⟩

theorem noB0 (g : F a c r d m s) (f : Full a c d P) (h : ¬T a P 0)
    (w : ∀ j, r+1≤j → j<a → T a P j) :
    win a c d m P 1 := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have z := anyHead g f (i:=1) (by omega)
  refine ⟨z.1,shortLoss (i:=1) g (by omega) (by omega) (by omega) ((row f).cutAt (by omega))
    ?_ z.2.1 ?_ ?_ ?_⟩
  · intro y p
    have t : y≠2*a := by
      intro ee; apply h
      exact f.2.2 _ p.1 _ (.inr (by omega)) (by unfold D; omega)
    have := p.2; unfold D at this; omega
  · intro j u
    refine ⟨fun p=>?_,fun t=>⟨w _ (by omega) u,by unfold D; omega⟩⟩
    have q : j≠0 := by rintro rfl; exact h p.1
    have := p.2; unfold D at this; omega
  · have y (k) (h1 : a-3≤k) (h2 : k<a) : cut a c P 1 k :=
      ⟨tipsFull g f h1 h2,by unfold D; omega⟩
    exact .inl ⟨rfl,y _ (by omega) (by omega),y _ (by omega) (by omega),y _ (by omega) (by omega)⟩
  exact ⟨headA g f (by omega),by unfold D; omega⟩

end
end EvenG

-- GOutside
namespace EvenG
open Interval Layers EvenH
noncomputable section
variable {a c r d x y b i j l k t v z n m s q u w p : Nat} {P Q : Board}

theorem outside (g : F a c r d m s) (f : Full a c d P) (h : T a P 0)
    (w : ∀ j, r+1≤j → j<a-1 → T a P j) (k : x=a-3 ∨ x=a-1) :
    win a c d m (cut a c P x) 1 := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have p := tipsFull g f (x:=x) (by omega) (by omega)
  have v : cut a c P x 1 := (before (by omega)).mpr (headA g f (by omega))
  have e : bot a (duo a c P x 1)%2=1 := by
    have := bottom g f; have := bd (a:=a) (by omega) p c
    have := bd (a:=a) (by omega) v c; unfold duo; omega
  have u : ∀ z, duo a c P x 1 z → z<2*a := by
    intro z t; have := t.1.2; have := t.2; unfold D at *; omega
  have eq (j) (l : j<a) :
      T a (duo a c P x 1) j ↔ j=0 ∨ r+1≤j ∧ j<x := by
    refine ⟨fun t=>?_,fun t=>⟨⟨?_,by unfold D; omega⟩,by unfold D; omega⟩⟩
    · have := t.1.2; have := t.2; unfold D at *; omega
    rcases t with rfl|t
    · exact h
    exact w j t.1 (by omega)
  have k0 (j) (l : a-3≤j) (u : j<a) :
      duo a c P x 1 j ↔ j≠x :=
    ⟨fun p e=>p.1.2 (.inl (by omega)),fun n=>
      ⟨⟨tipsFull g f l u,by unfold D; omega⟩,by unfold D; omega⟩⟩
  unfold duo at eq k0
  refine ⟨v,fabricLoss g ⟨1,1,x-r,((row f).cutAt (by omega)).cutAt (by omega),
    u,by unfold limits; omega,?_,?_,e⟩⟩
  · intro j l; rw [eq _ l]; unfold strip; omega
  unfold ends
  rw [k0 _ (by omega) (by omega),k0 _ (by omega) (by omega),k0 _ (by omega) (by omega)]
  rcases k with k|k
  · exact .inr (.inr (.inr (by omega)))
  exact .inr (.inr (.inl (by omega)))

#print axioms outside
#print axioms shortPair
#print axioms noB0

end
end EvenG

-- GEdge
namespace EvenG
open Interval Layers EvenH
noncomputable section
variable {a c r d x y b i j l k t v z n m s q u w p : Nat} {P Q : Board}

structure Edge (a c d m : Nat) (P : Board) : Prop where
  small : d=2*m
  row : GRow a c d P
  botEq : bot a P%2=0
  on : ∀ i, i<a → inner a d i → i≠m-1 → P i
  hole : ¬P (m-1)
  upper : ∀ z, a≤z → P z → z<a+m-1 ∨ 2*a-1≤z ∧ z<2*a+m-1

theorem Edge.first (g : F a c r d m s) (f : Full a c d P) (l : d=2*m) :
    Edge a c d m (cut a c P (m-1)) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  refine ⟨l,(EvenG.row f).cutAt (by omega),(anyHead g f (by omega)).2.1,?_,fun p=>p.2 (.inl rfl),?_⟩
  · intro i u w t; exact (hkeep (by omega) u).mpr ⟨f.2.1 i u w,t⟩
  intro z h p; have := p.2; unfold D at this; omega

theorem Edge.up (_g : F a c r d m s) (f : Edge a c d m P) (h : a≤x) :
    Edge a c d m (cut a c P x) := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le h
  exact ⟨f.small,f.row.cutAt (by omega),by rw [intact]; exact f.botEq,
    fun _ k w u=>(before (by omega)).mpr (f.on _ k w u),fun q=>f.hole q.1,
    fun _ k t=>f.upper _ k t.1⟩

theorem Edge.live (g : F a c r d m s) (f : Edge a c d m P) :
    leftN m P=m-1 ∧ shield d m P := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have v := f.small
  refine ⟨?_,?_,?_,f.on _ (by omega) (.inl (by omega)) (by omega)⟩
  · unfold leftN
    rw [popfull (fun i _ h=>f.on i (by omega) (.inl (by omega)) (by omega)),Nat.sub_zero]
  · intro j l u; rw [show j=m-1 by omega]; exact f.hole
  unfold rightN
  rw [popfull (fun i l h=>f.on i (by omega) (.inl (by omega)) (by omega))]
  omega

theorem Edge.attack (g : F a c r d m s) (f : Edge a c d m P)
    (l : x<m-1) (p : P x) : bell d m (cut a c P x) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  obtain ⟨t,z⟩ := f.live g
  rw [bellIff,noTail g l]
  have e : leftN m (cut a c P x)+1=leftN m P :=
    popDrop (Nat.zero_le _) l p (fun _ _ k=>hkeep (by omega) (by omega))
  exact ⟨by omega,z⟩

end
end EvenG

-- GEdgePlay
namespace EvenG
open Interval Layers EvenH
noncomputable section
variable {a c r d x y b i j l k t v z n m s q u w p : Nat} {P Q : Board}

def flank (a m : Nat) (P : Board) := pop P a (a+m-1)
theorem asArm (g : F a c r d m s) (f : GRow a c d P)
    (w : ∀ z, a≤z → P z → z<a+m-1) :
    Arm a c r d m true P ∧ nUpper a P=flank a m P := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  refine ⟨⟨f,?_,fun z h t=>show z<a+(m-1) from by have := w _ h t; omega⟩,?_⟩
  · intro z p
    by_cases v : a≤z
    · have := w _ v p; omega
    omega
  unfold nUpper flank
  rw [Gap.add _ (j:=a+m-1) (by omega) (by omega),pop0 (l:=a+m-1)
    (fun z u _ p=>by have := w _ (by omega) p; omega),Nat.add_zero]

theorem Edge.cross (g : F a c r d m s) (f : Edge a c d m P)
    (o : flank a m P%2=1) : win a c d m P (a-3) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have t := f.on (a-3) (by omega) (.inr (by omega)) (by omega)
  have e := bd (a:=a) (by omega) t c
  have k := f.botEq
  obtain ⟨q,u⟩ := asArm g (f.row.cutAt (x:=a-3) (by omega)) (by
    intro z h p; have := f.upper _ h p.1; have := p.2; unfold D at this; omega)
  have eq : flank a m (cut a c P (a-3))=flank a m P :=
    popEq (fun _ h l=>and_iff_left (by unfold D; omega))
  have lf : leftN m (cut a c P (a-3))=m-1 := by
    rw [show leftN m (cut a c P (a-3))=leftN m P from
      popEq (fun _ _ l=>before (by omega)),(f.live g).1]
  have y : shield d m (cut a c P (a-3)) := by
    refine ⟨?_,?_,(before (by omega)).mpr (f.live g).2.2.2⟩
    · intro j l b p; exact (f.live g).2.1 _ l b p.1
    have z : rightN d m (cut a c P (a-3))=rightN d m P :=
      popEq (fun _ _ k=>before (by omega))
    rw [z]; exact (f.live g).2.2.1
  exact ⟨t,(armLoss g q).mpr ⟨fun z=>by have := (bellIff.mp z).1; omega,
    by omega,.inr ⟨rfl,y⟩⟩⟩

end
end EvenG

-- GEdgeRet
namespace EvenG
open Interval Layers EvenH
noncomputable section
variable {a c r d x y b i j l k t v z n m s q u w p : Nat} {P Q : Board}

theorem Edge.clear (g : F a c r d m s) (f : Edge a c d m P)
    (l : m≤x) (u : x≤d) (p : P x) :
    win a c d m (cut a c P x) 0 := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have k := f.small
  have b := f.botEq
  have t : cut a c P x 0 := (before (by omega)).mpr
    (f.on 0 (by omega) (.inl (by omega)) (by omega))
  have := bd (a:=a) (by omega) p c; have := bd (a:=a) (by omega) t c
  refine ⟨t,(bareG g ?_).mpr ⟨?_,by omega⟩⟩
  · intro z q; apply Nat.lt_of_not_ge; intro h
    have := f.upper _ h q.1.1; have := q.1.2; have := q.2
    unfold D at *; omega
  intro w
  have y := (f.live g).2.2.1
  have z := w.2.2.1
  have q : pop (duo a c P x 0) (d-m) (d+1)+1=rightN d m P := by
    apply popDrop (x:=x) (by omega) (by omega) p
    intro j h v; unfold duo
    rw [hkeep (by omega) (by omega),and_iff_left (by omega),hkeep (by omega) (by omega)]
  unfold duo at q; omega

theorem Edge.tips (g : F a c r d m s) (f : Edge a c d m P)
    (l : flank a m P%2=0) (p : P x) (h : a-3≤x) (v : x<a) :
    lost a c d m (duo a c P x (d+1)) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have y := f.on (d+1) (by omega) (.inl (by omega)) (by omega)
  have b := f.botEq
  have z := (before (P:=P) (x:=x) (y:=d+1) (a:=a) (c:=c) (by omega)).mpr y
  have := bd v p c; have := bd (a:=a) (by omega) z c
  obtain ⟨t,u⟩ := asArm g (P:=duo a c P x (d+1)) ((f.row.cutAt (by omega)).cutAt (by omega)) (by
    intro j k q; have := f.upper _ k q.1.1; have := q.1.2; unfold D at this; omega)
  have e : flank a m (duo a c P x (d+1))=flank a m P := by
    apply popEq
    intro j k n
    rw [duo_eq]
    exact and_iff_left (by unfold Gone D; omega)
  exact armEven g t (endOff fun h=>h.2 (.inl rfl)) (by unfold duo; omega) (by omega)

end
end EvenG

-- GEdgeLoss
namespace EvenG
open Interval Layers EvenH
noncomputable section
variable {a c r d x y b i j l k t v z n m s q u w p : Nat} {P Q : Board}

theorem Edge.isTop (g : F a c r d m s) (f : Edge a c d m P)
    (e : flank a m P%2=0) (p : win a c d m P x) :
    2*a-1≤x ∧ x<2*a+m-1 := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have u := p.1
  have no := recursion.mp p.2
  by_cases h : a≤x
  · rcases f.upper _ h u with z|z
    · have v : flank a m (cut a c P x)+1=flank a m P :=
        popDrop h z u (fun _ l q=>and_congr_right fun _=>by unfold D; omega)
      exact False.elim (no.2 ⟨_,(f.up g h).cross g (by omega)⟩)
    exact z
  apply False.elim
  by_cases l : x<m-1
  · exact no.1 (f.attack g l u)
  have n : x≠m-1 := by rintro rfl; exact f.hole u
  by_cases k : x≤d
  · exact no.2 ⟨_,f.clear g (by omega) k u⟩
  apply no.2
  rcases f.row.1 x u with z|z
  · have x0 : x=d+1 := by omega
    subst x
    have q := f.on (a-3) (by omega) (.inr (by omega)) (by omega)
    refine ⟨a-3,⟨q,by unfold D; omega⟩,?_⟩
    change lost a c d m (duo a c P (d+1) (a-3))
    rw [swapped]; exact f.tips g e q (by omega) (by omega)
  exact ⟨d+1,(before (by omega)).mpr
    (f.on _ (by omega) (.inl (by omega)) (by omega)),f.tips g e u z (by omega)⟩

theorem Edge.result (g : F a c r d m s) (f : Edge a c d m P) :
    lost a c d m P ↔ flank a m P%2=0 ∧ pop P (2*a-1) (2*a+m-1)%2=0 := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  by_cases l : flank a m P%2=0
  · rw [and_iff_right l]
    refine oneRow (I:=fun Q=> Edge a c d m Q ∧ flank a m Q%2=0) ⟨f,l⟩
      ⟨2*a+m-1,?_⟩ (by omega) ?_ (fun _ v _=>v.1.isTop g v.2) ?_
    · intro z p
      by_cases k : a≤z
      · have := f.upper _ k p; omega
      omega
    · intro Q u p
      have := (u.1.live g).1; have := (bellIff.mp p).1; omega
    intro Q k i u _ _
    exact ⟨k.1.up g (by omega),by
      have v : flank a m (cut a c Q i)=flank a m Q :=
        popEq (fun _ _ l=>before (by omega))
      rw [v]; exact k.2⟩
  exact iff_of_false (fun h=>(recursion.mp h).2 ⟨_,f.cross g (by omega)⟩) (fun q=>l q.1)

#print axioms Edge.result

end
end EvenG

-- GA
namespace EvenG
open Interval Layers EvenH
noncomputable section
variable {a c r d x y b i j l k t v z n m s q u w p : Nat} {P Q : Board}

structure ReadyG (a c r d m : Nat) (P : Board) : Prop where
  full : Full a c d P
  west : ∀ j, j<m-1 → T a P j
  east : ∀ j, r≤j → j<a → T a P j

theorem ReadyG.edge (g : F a c r d m s) (f : ReadyG a c r d m P)
    (e : d=2*m) :
    win a c d m P (m-1) ↔ cs a P 0 (m-1)%2=1 := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have q := Edge.first g f.full e
  have z : flank a m (cut a c P (m-1))=m-1 := by
    unfold flank
    rw [popfull (by
      intro z l h
      obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le l
      exact ⟨f.west _ (by omega),by unfold D; omega⟩)]
    omega
  have u : pop (cut a c P (m-1)) (2*a-1) (2*a+m-1)=1+cs a P 0 (m-1) := by
    rw [Gap.add _ (j:=2*a) (by omega) (by omega)]
    have p : cut a c P (m-1) (2*a-1) := by
      refine ⟨?_,by unfold D; omega⟩
      rw [show 2*a-1=a+(a-1) by omega]; exact f.east _ (by omega) (by omega)
    rw [popSingle (by omega) (by omega) p (fun _ l h _=>by omega)]
    unfold cs C
    rw [←offsetPop,Nat.add_zero,show 2*a+(m-1)=2*a+m-1 by omega]
    exact congrArg (1+·) (popEq (fun _ l h=>and_iff_left (by unfold D; omega)))
  rw [win,goodAt,and_iff_right (headA g f.full (by omega)),←show lost a c d m
    (cut a c P (m-1)) ↔ Loss a c (bell d m) (cut a c P (m-1)) from Iff.rfl,
    q.result g,z,u]; omega

def choose (a r d m : Nat) (P : Board) (i : Nat) :=
  (i=a-2 ∧ bs a P 0 (a-2)%2=0 ∧ cs a P (r-2) (a-2)%2=0) ∨
  (i=m-1 ∧ d=2*m ∧ cs a P 0 (m-1)%2=1) ∨
  (m≤i ∧ i≤d+1 ∧ bs a P 0 i%2=0 ∧ cs a P (i-m) i%2=0)

theorem chooseA (g : F a c r d m s) (f : ReadyG a c r d m P)
    (l : x<a) : win a c d m P x ↔ choose a r d m P x := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have mid := middleEnd g f.full f.west (fun j h u=>f.east j h (by omega))
  have k (x) (h : m≤x) (u : x≤d+1) : win a c d m P x ↔
      bs a P 0 x%2=0 ∧ cs a P (x-m) x%2=0 := by
    rw [show x-m=x+1-c by omega]; exact late g f.full (by omega) u
  constructor
  · intro p
    rcases f.full.1 _ p.1 with j|j
    · by_cases y : m≤x
      · exact .inr (.inr ⟨y,by omega,(k x y (by omega)).mp p⟩)
      by_cases e : x=m-1 ∧ d=2*m
      · obtain ⟨rfl,z⟩ := e
        exact .inr (.inl ⟨rfl,z,(f.edge g z).mp p⟩)
      by_cases u : x=0
      · subst x
        have t := (zero g f.full).mp p
        unfold bs at t
        rw [popfull f.east] at t; omega
      exact False.elim ((recursion.mp p.2).2 ⟨_,shortPair g f.full (by omega)
        (by omega) (by omega) (fun _ h=>f.west _ (by omega)) (fun _ h=>f.east _ (by omega))⟩)
    by_cases u : x=a-2
    · subst x; exact .inl ⟨rfl,mid.mp p⟩
    exact False.elim ((recursion.mp p.2).2 ⟨_,outside g f.full (f.west 0 (by omega))
      (fun _ h v=>f.east _ (by omega) (by omega)) (by omega)⟩)
  rintro (⟨rfl,u⟩|⟨rfl,e,u⟩|⟨h,u,p⟩)
  · exact mid.mpr u
  · exact (f.edge g e).mpr u
  exact (k x h u).mpr p

#print axioms chooseA

end
end EvenG

-- GPhysical
namespace EvenG
open Interval Layers EvenH
noncomputable section
variable {a c r d x y b i j l k t v z n m s q u w p : Nat} {P Q : Board}

abbrev reduced (a c d : Nat) (P : Board) := slide (8*a-2*c) (inner a d) P

theorem GFront (g : F a c r d m s)
    (f : Front a c (Physical.Board a c) (8*a-2*c+t) P) :
    Front a c (inner a d) t (reduced a c d P) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  exact slideFront _ f (fun _ _=>fullAfter g.grid.region (by omega) _)

theorem moveG (g : F a c r d m s)
    (f : Front a c (Physical.Board a c) (8*a-2*c+t) P) (h : a≤t) :
    goodAt a c off P x ↔ ∃ j, x=8*a-2*c+j ∧ win a c d m (reduced a c d P) j := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have v : ∀ j, a≤j → inner a d j := fun _ _=>.inr (by omega)
  exact ((fromG g).gate v).moves (f.freeze v h) (shut (i:=m-1) (by omega) (by omega)
    ((GFront g f).2.1 _ (by omega) (.inl (by omega))))

theorem Bcount (_g : F a c r d m s) (P : Board) (l u : Nat) :
    bs a (reduced a c d P) l u=pop P (8*a-2*c+a+l) (8*a-2*c+a+u) := by
  rw [offsetPop]
  unfold bs T; apply popEq
  intro z _ _
  unfold reduced slide
  rw [and_iff_right (show inner a d (a+z) from .inr (by omega)),Nat.add_assoc]

theorem Ccount (_g : F a c r d m s) (P : Board) (l u : Nat) :
    cs a (reduced a c d P) l u=pop P (8*a-2*c+2*a+l) (8*a-2*c+2*a+u) := by
  rw [offsetPop]
  unfold cs C; apply popEq
  intro z _ _
  unfold reduced slide
  rw [and_iff_right (show inner a d (2*a+z) from .inr (by omega)),Nat.add_assoc]

end
end EvenG

end Twenty
