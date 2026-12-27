import TwentyGArmLoss
namespace Twenty
open _root_.EvenH
-- GLane
namespace EvenG
open Interval Layers EvenH
noncomputable section
variable {a c r d x y b i j l k t v z n m s q u w p : Nat} {P Q : Board}

/-- A split after a short ordinary move. A low upper point is strictly
    before i. The high group starts at r+i. -/
structure Lane (a c r d m i : Nat) (P : Board) : Prop where
  row : GRow a c d P
  small : ∀ z, P z → z<2*a
  edge : i<m
  gap : ∀ j, j<a → T a P j → j<i ∨ r+i≤j

theorem Lane.smallStep (f : Lane a c r d m i P) (x) :
    Lane a c r d m i (cut a c P x) :=
  ⟨f.row.cutAt (by omega),fun _ v=>f.small _ v.1,f.edge,fun _ h p=>f.gap _ h p.1⟩

theorem upperEq (a) (P : Board) : nUpper a P=bs a P 0 a := by
  unfold bs T; rw [←offsetPop,Nat.add_zero,show a+a=2*a by omega]


theorem Lane.lowOnly (g : F a c r d m s) (f : Lane a c r d m i P)
    (h : ∀ j, r≤j → j<a → ¬T a P j) :
    Arm a c r d m true P ∧ nUpper a P=low a r P := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have := f.edge
  constructor
  · refine ⟨f.row,f.small,?_⟩
    intro z l p
    have := f.small z p
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le l
    have t := f.gap j (by omega) p
    have e : j<r := Nat.lt_of_not_ge (fun u=>h j u (by omega) p)
    simp only [ite_true]; omega
  rw [upperEq,splitB g.toFrame,show high a r P=0 from pop0 h,Nat.add_zero]

theorem Lane.highOnly (g : F a c r d m s) (f : Lane a c r d m i P)
    (h : ∀ j, j<r → ¬T a P j) :
    Arm a c r d m false P ∧ nUpper a P=high a r P := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  constructor
  · refine ⟨f.row,f.small,?_⟩
    intro z l p
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le l
    have e : r≤j := Nat.le_of_not_gt (fun u=>h j u p)
    change a+r≤a+j; omega
  rw [upperEq,splitB g.toFrame,show low a r P=0 from pop0 (fun j _=>h j),Nat.zero_add]

end
end EvenG

-- GReturn
namespace EvenG
open Interval Layers EvenH
noncomputable section
variable {a c r d x y b i j l k t v z n m s q u w p : Nat} {P Q : Board}

theorem east (g : F a c r d m s) (f : Lane a c r d m i P)
    (q : P (d+1)) (e : bot a P%2=1) (o : low a r P%2=0) :
    win a c d m P (d+1) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have := f.edge
  have u := (f.smallStep (d+1)).lowOnly g (by
    intro j l h t; exact t.2 (by unfold D; omega))
  refine ⟨q,armEven g u.1 (endOff fun z=>z.2 (.inl rfl)) ?_ ?_⟩
  · have := bd (a:=a) (by omega) q c; omega
  have v : low a r (cut a c P (d+1))=low a r P := by
    apply popEq
    intro j _ h
    rw [hitLow g.toRange (by omega) h]
    exact ⟨And.left,fun p=>⟨p,by have := f.gap _ (by omega) p; omega⟩⟩
  rwa [u.2,v]

theorem west (g : F a c r d m s) (f : Lane a c r d m i P)
    (q : P 0) (e : bot a P%2=1) (o : high a r P%2=0) (h : ¬bell d m (cut a c P 0)) :
    win a c d m P 0 := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have u := (f.smallStep 0).highOnly g (by
    intro j l t; exact t.2 (by unfold D; omega))
  refine ⟨q,armEven g u.1 h ?_ ?_⟩
  · have := bd (a:=a) (by omega) q c; omega
  have v : high a r (cut a c P 0)=high a r P :=
    popEq fun _ l u=>and_iff_left (by unfold D; omega)
  rwa [u.2,v]

theorem Lane.zero (g : F a c r d m s) (f : Lane a c r d m i P)
    (n : low a r P≠0) : P 0 := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  obtain ⟨j,_,l,p⟩ := popPoint n
  exact f.row.2.2 _ p _ (.inl (by omega)) (by unfold D; omega)

theorem Lane.last (g : F a c r d m s) (f : Lane a c r d m i P)
    (n : high a r P≠0) : P (d+1) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  obtain ⟨j,v,l,p⟩ := popPoint n
  exact f.row.2.2 _ p _ (.inl (by omega)) (by unfold D; omega)

theorem Lane.median (g : F a c r d m s) (f : Lane a c r d m i P)
    (n : high a r P≠0) (e : high a r P%2=0) : P (m-1) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  by_cases h : pop (T a P) r (a-1)=0
  · unfold high at *
    have w : pop (T a P) r a = bit (T a P) (a-1) := by
      rw [Gap.add _ (j:=a-1) (by omega) (by omega),h,Nat.zero_add]
      exact (bitPop (T a P) (a-1) |>.trans (Eq.refl _)) |> fun t=>by rwa [Nat.sub_add_cancel (by omega)] at t
    rcases digit (T a P) (a-1) with ⟨y,_⟩|⟨y,_⟩ <;> omega
  obtain ⟨j,v,l,p⟩ := popPoint h
  exact f.row.2.2 _ p _ (.inl (by omega)) (by unfold D; omega)

end
end EvenG

-- GTwin
namespace EvenG
open Interval Layers EvenH
noncomputable section
variable {a c r d x y b i j l k t v z n m s q u w p : Nat} {P Q : Board}

/-- To certify a family of losses one can answer within it or give
    an independent refutation of that particular move. -/
theorem closeFamily {I J : Mark} (h : I P) (b : bounded P)
    (live : ∀ P, I P → ¬J P)
    (step : ∀ P, I P → ∀ x, goodAt a c J P x → ∃ y, cut a c P x y ∧ I (duo a c P x y)) :
    Loss a c J P := by
  obtain ⟨l,f⟩ := b
  induction t : count P l using Nat.strongRecOn generalizing P with
  | ind n ih =>
    refine recursion.mpr ⟨live _ h,?_⟩
    rintro ⟨x,w⟩
    obtain ⟨y,q,v⟩ := step _ h x w
    have lt : count (duo a c P x y) l<count P l :=
      size_down (fun _ z=>z.1.1) w.1 (fun p=>p.1.2 (.inl rfl)) l (f _ w.1)
    exact (recursion.mp w.2).2 ⟨_,q,ih _ (t ▸ lt) v (fun _ q=>f _ q.1.1) rfl⟩

theorem Lane.reply (g : F a c r d m s) (f : Lane a c r d m i P)
    (h : bot a P%2=0) (u : low a r P%2=0) (v : high a r P%2=0)
    (q : low a r P≠0) (w : high a r P≠0)
    (l : x<a) (p : P x) : ¬lost a c d m (cut a c P x) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have := f.edge
  have := bd l p c
  intro e; apply (recursion.mp e).2
  by_cases t : i≤x ∧ x≠d+1
  · have k : low a r (cut a c P x)=low a r P := by
      apply popEq; intro j _ k
      rw [hitLow g.toRange l k]
      exact ⟨And.left,fun z=>⟨z,by have := f.gap _ (by omega) z; omega⟩⟩
    exact ⟨_,east g (f.smallStep x) ((hkeep l (by omega)).mpr ⟨f.last g w,by omega⟩)
      (by omega) (by omega)⟩
  by_cases y : x=0
  · subst x
    have u := (armLoss g ((f.smallStep 0).highOnly g (by
      intro j l p; exact p.2 (by unfold D; omega))).1).mp e
    have l := u.2.2; simp at l; omega
  have k : high a r (cut a c P x)%2=0 := by
    by_cases u : x=d+1
    · rw [show high a r (cut a c P x)=0 from pop0
        (fun _ l k z=>z.2 (by unfold D; omega))]
    have z : high a r (cut a c P x)=high a r P := by
      apply popEq; intro j h k
      rw [hitHigh g.toRange (by omega) l h k]
      exact ⟨And.left,fun z=>⟨z,by have := f.gap _ k z; omega⟩⟩
    rwa [z]
  refine ⟨_,west g (f.smallStep x) ((hkeep l (by omega)).mpr ⟨f.zero g q,by omega⟩)
    (by omega) k ?_⟩
  by_cases a0 : x=d+1
  · exact endOff fun z=>z.1.2 (.inl (by omega))
  exact shut (i:=m-1) (by omega) (by omega)
    ⟨⟨f.median g w v,by unfold D; omega⟩,by unfold D; omega⟩

end
end EvenG

-- GLaneEven
namespace EvenG
open Interval Layers EvenH
noncomputable section
variable {a c r d x y b i j l k t v z n m s q u w p : Nat} {P Q : Board}

def keep (a c r d m i : Nat) (P : Board) :=
  Lane a c r d m i P ∧ ¬bell d m P ∧ even a r P

theorem laneEven (g : F a c r d m s) (f : Lane a c r d m i P)
    (u : ¬bell d m P) (e : even a r P) : lost a c d m P := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  refine closeFamily (I:=keep a c r d m i) ⟨f,u,e⟩ ⟨_,f.small⟩ (fun _ p=>p.2.1) ?_
  rintro Q ⟨b,k,h,v,w⟩ x ⟨p,t⟩
  by_cases l : x<a
  · have no (q : lost a c d m Q) := (recursion.mp q).2 ⟨x,p,t⟩
    by_cases y : low a r Q=0
    · have z := b.highOnly g (fun _ q p=>by
        have := contains (Nat.zero_le _) q p; unfold low at y; omega)
      exact False.elim (no (armEven g z.1 k h (by rwa [z.2])))
    by_cases z : high a r Q=0
    · have j := b.lowOnly g (fun _ l u p=>by
        have := contains l u p; unfold high at z; omega)
      exact False.elim (no (armEven g j.1 k h (by rwa [j.2])))
    exact False.elim (b.reply g h v w y z l p t)
  have := b.small _ p
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt l)
  change T a Q j at p
  by_cases y : j<r
  · have := ld (c:=c) g.toRange y p
    obtain ⟨i',_,u,q⟩ := popPoint (show low a r (cut a c Q (a+j))≠0 by omega)
    have := ld (c:=c) g.toRange u q
    refine ⟨_,q,(b.smallStep _).smallStep _,?_,?_⟩
    · unfold duo; rw [guardUp g (by omega),guardUp g (by omega)]; exact k
    unfold even duo; rw [intact,intact]; omega
  have := hd (c:=c) g.toRange (by omega) (by omega) p
  obtain ⟨i',l,u,q⟩ := popPoint (show high a r (cut a c Q (a+j))≠0 by omega)
  have := hd (c:=c) g.toRange l u q
  refine ⟨_,q,(b.smallStep _).smallStep _,?_,?_⟩
  · unfold duo; rw [guardUp g (by omega),guardUp g (by omega)]; exact k
  unfold even duo; rw [intact,intact]; omega

#print axioms laneEven

end
end EvenG

-- GY
namespace EvenG
open Interval Layers EvenH
noncomputable section
variable {a c r d x y b i j l k t v z n m s q u w p : Nat} {P Q : Board}

structure Stage (a c r d : Nat) (P : Board) : Prop where
  row : GRow a c d P
  base : ∀ i, i≤d+1 → P i
  gone : ¬P (a-2)
  even : bot a P%2=0
  far : ∀ j, j<a → T a P j → j<a-2
  roof : ∀ z, 2*a≤z → P z → 2*a+r-2≤z ∧ z<3*a-2

theorem Ystart (g : F a c r d m s) (f : Full a c d P) :
    Stage a c r d (cut a c P (a-2)) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have := bottom g f
  have := bd (a:=a) (x:=a-2) (by omega) (f.2.1 _ (by omega) (.inr (by omega))) c
  refine ⟨(row f).cutAt (by omega),fun _ l=>(before (by omega)).mpr (headA g f l),
    fun u=>u.2 (.inl rfl),by omega,?_,?_⟩
  · intro j h t; have := t.2; unfold D at this; omega
  intro z h t; have := t.2; unfold D at this; omega

theorem Stage.up (f : Stage a c r d P) (g : F a c r d m s) (l : a≤x) :
    Stage a c r d (cut a c P x) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le l
  exact ⟨f.row.cutAt (by omega),fun _ k=>(before (by omega)).mpr (f.base _ k),
    fun h=>f.gone h.1,by rw [intact]; exact f.even,
    fun j h p=>f.far j h p.1,fun _ u p=>f.roof _ u p.1⟩

theorem Stage.lim (f : Stage a c r d P) (p : P x) : x<3*a := by
  by_cases h : x<2*a
  · omega
  have := f.roof x (by omega) p; omega

theorem Stage.clear (f : Stage a c r d P) (g : F a c r d m s) (l : i≤d+1)
    (z) (p : cut a c P i z) : z<2*a := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  apply Nat.lt_of_not_ge; intro k
  have := f.roof _ k p.1
  exact p.2 (by unfold D; omega)

theorem Stage.after (f : Stage a c r d P) (g : F a c r d m s) (l : i<m) :
    Lane a c r d m i (cut a c P i) ∧ low a r (cut a c P i)=left a P i ∧
      high a r (cut a c P i)=right a r P i := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  refine ⟨⟨f.row.cutAt (by omega),f.clear g (by omega),l,?_⟩,?_,?_⟩
  · intro j h t; have := t.2; unfold D at this; omega
  · unfold low left
    apply Gap.intervalPop _ _ (by omega) (by omega)
    intro j u h; rw [hitLow g.toRange (by omega) h]; simp
  unfold high right
  apply Gap.intervalPop _ _ (by omega) (by omega)
  intro j u h; rw [hitHigh g.toRange (by omega) (by omega) u h]; simp [h,Nat.add_comm]

end
end EvenG

-- GYAlert
namespace EvenG
open Interval Layers EvenH
noncomputable section
variable {a c r d x y b i j l k t v z n m s q u w p : Nat} {P Q : Board}

def hush (a c d m : Nat) (P : Board) :=
  ∀ i, i≤d+1 → ¬win a c d m P i

theorem Stage.alert (g : F a c r d m s) (f : Stage a c r d P) (l : i≤d+1)
    (p : win a c d m P i) : i≤m-1 ∧ left a P i%2=1 ∧
      (i=m-1 ∨ right a r P i%2=1) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have := f.even
  have := bd (a:=a) (by omega) p.1 c
  have h := (recursion.mp p.2).2
  by_cases u : i<m
  · obtain ⟨b,lp,rp⟩ := f.after g u
    have e : left a P i%2=1 := by
      apply Classical.byContradiction; intro j
      have w := (hkeep (a:=a) (x:=i) (c:=c) (by omega) (by show d+1<a; omega)).mpr
        (show P (d+1) ∧ d+1≠i from ⟨f.base _ (by omega),by omega⟩)
      exact h ⟨_,east g b w (by omega) (by omega)⟩
    refine ⟨by omega,e,?_⟩
    by_cases k : i=m-1
    · exact .inl k
    right; apply Classical.byContradiction; intro t
    refine h ⟨_,west g b (b.zero g (by omega)) (by omega) (by omega) ?_⟩
    exact shut (i:=m-1) (by omega) (by omega)
      ⟨⟨f.base _ (by omega),by unfold D; omega⟩,by unfold D; omega⟩
  apply False.elim; apply h
  have q : cut a c P i 0 := ⟨f.base _ (by omega),by unfold D; omega⟩
  have := bd (a:=a) (by omega) q c
  refine ⟨0,q,(bareG g ?_).mpr ⟨?_,by omega⟩⟩
  · intro z p
    have := f.clear g l z p.1; have := p.1.2; have := p.2
    unfold D at *; omega
  exact shut (i:=m-1) (by omega) (by omega)
    ⟨⟨f.base _ (by omega),by unfold D; omega⟩,by unfold D; omega⟩

theorem Stage.replyEnd (g : F a c r d m s) (f : Stage a c r d P)
    (e : left a P (m-1)%2=0) (l : a-3≤x) (h : x<a) (p : P x) :
    win a c d m (cut a c P x) (m-1) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have z := f.after g (i:=m-1) (by omega)
  have b := (z.1.smallStep x).lowOnly g (by
    intro j k u t
    have := f.far _ u t.1.1; have := t.1.2; unfold D at this; omega)
  have v : low a r (duo a c P (m-1) x)=left a P (m-1) := by
    rw [←z.2.1]
    unfold low duo; apply popEq
    intro j _ t; rw [hitLow g.toRange h t]; exact and_iff_left (by omega)
  have w := f.base (m-1) (by omega)
  have y : cut a c P (m-1) x := (hkeep (by omega) h).mpr ⟨p,by omega⟩
  have := f.even; have := bd (a:=a) (by omega) w c; have := bd h y c
  refine ⟨(before (by omega)).mpr w,?_⟩
  change lost a c d m (duo a c P x (m-1)); rw [swapped]
  refine armEven g b.1 ?_ (by unfold duo; omega) (by unfold duo; rw [b.2.trans v]; exact e)
  intro j
  have u : leftN m (duo a c P (m-1) x)=m-1 := by
    unfold leftN; rw [popfull (by
      intro z _ k; exact (before (by omega)).mpr ((before k).mpr (f.base z (by omega)))),Nat.sub_zero]
  have t := (bellIff.mp j).1; omega

end
end EvenG

-- GYQuiet
namespace EvenG
open Interval Layers EvenH
noncomputable section
variable {a c r d x y b i j l k t v z n m s q u w p : Nat} {P Q : Board}

theorem redundant (h : D a c y x) : cut a c (cut a c P x) y = cut a c P y := by
  funext z; apply propext
  exact ⟨fun u=>⟨u.1.1,u.2⟩,fun p=>⟨⟨p.1,fun e=>p.2 (D.trans h e)⟩,p.2⟩⟩

theorem hushAfter (g : F a c r d m s) (f : Stage a c r d P)
    (u : hush a c d m P) (b : a≤x)
    (ok : ∀ i, i≤m-1 → left a (cut a c P x) i%2=1 →
      (i=m-1 ∨ right a r (cut a c P x) i%2=1) → D a c i x) :
    hush a c d m (cut a c P x) := by
  intro i l w
  obtain ⟨h,j,v⟩ := (f.up g b).alert g l w
  exact u _ l ⟨w.1.1,by rw [← redundant (P:=P) (ok _ h j v)]; exact w.2⟩

theorem Stage.anchor (f : Stage a c r d P) (g : F a c r d m s)
    (h : 2*a≤x) (p : P x) (l : m-2≤i) (u : i≤m) :
    T a P i ∧ D a c (a+i) x := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have := f.roof _ h p
  have t : D a c (a+i) x := by unfold D; omega
  exact ⟨f.row.2.2 _ p _ (.inr (by omega)) t,t⟩

theorem leftSame (h : j<a) (k : m≤j+1) (t : m≤a) :
    left a (cut a c P (a+j)) (m-1) = left a P (m-1) := by
  apply popEq; intro z _ v
  rw [topMove h (by omega),and_iff_left (by omega)]

theorem Stage.noC (f : Stage a c r d P) (g : F a c r d m s)
    (h : m-2≤j) (u : j≤m) :
    cs a (cut a c P (a+j)) 0 a=0 := by
  apply pop0
  intro y l b v
  exact v.2 (f.anchor g (by omega) v.1 h u).2

theorem vanish (g : F a c r d m s) (f : Stage a c r d P)
    (u : hush a c d m P) (h : 2*a≤x) (p : P x) :
    hush a c d m (cut a c P x) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have := f.roof _ h p
  apply hushAfter g f u (by omega)
  intro i e _ _; unfold D; omega

end
end EvenG

-- GYChoice
namespace EvenG
open Interval Layers EvenH
noncomputable section
variable {a c r d x y b i j l k t v z n m s q u w p : Nat} {P Q : Board}

/-- On the left, the last deletion changes only odd prefixes to even.
    On the right, use the first point and the corresponding suffixes. -/
theorem Stage.select (f : Stage a c r d P) (g : F a c r d m s)
    (o : bs a P 0 a%2=1) :
    ∃ j, j<a ∧ T a P j ∧ cs a (cut a c P (a+j)) 0 a=0 ∧
      left a (cut a c P (a+j)) (m-1)%2=0 ∧
      (∀ i, i≤m-1 → j<i → left a (cut a c P (a+j)) i%2=0) ∧
      (∀ i, r+i≤j → right a r (cut a c P (a+j)) i%2=0) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have n (h : ¬T a P (m-1)) (j : Nat) : cs a (cut a c P (a+j)) 0 a=0 := by
    apply pop0
    intro y l b v; exact h (f.anchor g (by omega) v.1 (by omega) (by omega)).1
  by_cases v : left a P (m-1)%2=1
  · obtain ⟨j,_,l,p,z⟩ := Gap.popmax (show pop (T a P) 0 (m-1)≠0 by unfold left at v; omega)
    have k (i) (h : i≤m-1) (u : j<i) : left a (cut a c P (a+j)) i%2=0 := by
      have e : left a P (m-1)=left a P i := by
        unfold left
        rw [Gap.add _ (j:=i) (by omega) h,pop0 (l:=i) (fun _ g b=>z _ (by omega) b),Nat.add_zero]
      have t : left a (cut a c P (a+j)) i+1=left a P i :=
        popDrop (Nat.zero_le _) u p (fun _ _ b=>topMove (by omega) (by omega))
      omega
    refine ⟨j,by omega,p,?_,k _ (by omega) l,k,by intro; omega⟩
    by_cases y : j=m-2
    · exact f.noC g (by omega) (by omega)
    apply pop0
    intro i _ _ t
    exact z (m-2) (by omega) (by omega) (f.anchor g (by omega) t.1 (by omega) (by omega)).1
  have k (j) (l : m-1≤j) (u : j<a) :
      left a (cut a c P (a+j)) (m-1)%2=0 := by
    rw [leftSame u (by omega) (by omega)]; omega
  by_cases p : T a P (m-1)
  · exact ⟨m-1,by omega,p,f.noC g (by omega) (by omega),k _ (by omega) (by omega),
      by intro; omega,by intro; omega⟩
  by_cases mid : pop (T a P) (m-1) r≠0
  · obtain ⟨j,l,b,t⟩ := popPoint mid
    exact ⟨j,by omega,t,n p _,k _ l (by omega),by intro; omega,by intro; omega⟩
  have u : high a r P%2=1 := by
    rw [splitB g.toFrame] at o
    unfold low at o; rw [Gap.add _ (j:=m-1) (by omega) (by omega)] at o
    unfold left at v; omega
  obtain ⟨j,l,b,t,e⟩ := popMin (show pop (T a P) r a≠0 by unfold high at u; omega)
  refine ⟨j,b,t,n p _,k _ (by omega) b,by intro; omega,?_⟩
  intro i h
  have w : high a r P=right a r P i := by
    unfold right high
    rw [Gap.add _ (j:=r+i) (by omega) (by omega),pop0 (r:=r+i)
      (fun _ q v=>e _ q (by omega)),Nat.zero_add]
  have y : right a r (cut a c P (a+j)) i+1=right a r P i :=
    popDrop h b t (fun _ _ u=>topMove b u)
  omega

end
end EvenG

-- GYRepair
namespace EvenG
open Interval Layers EvenH
noncomputable section
variable {a c r d x y b i j l k t v z n m s q u w p : Nat} {P Q : Board}

def shelter (a c r d m : Nat) (P : Board) :=
  Stage a c r d P ∧ hush a c d m P ∧ left a P (m-1)%2=0 ∧
    bs a P 0 a%2=0 ∧ cs a P 0 a%2=0

theorem Stage.repair (f : Stage a c r d P) (g : F a c r d m s) (k : hush a c d m P)
    (bad : bs a P 0 a%2=1 ∨ left a P (m-1)%2=0 ∧ cs a P 0 a%2=1) :
    ∃ y, P y ∧ shelter a c r d m (cut a c P y) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  by_cases o : bs a P 0 a%2=1
  · obtain ⟨j,l,p,t,e,w,v⟩ := f.select g o
    have b := dropB (c:=c) l p
    have u := f.far j l p
    refine ⟨_,p,f.up g (by omega),hushAfter g f k (by omega) ?_,e,by omega,by omega⟩
    intro i h q z
    have r0 : i≤j := Nat.le_of_not_gt fun s=>by have := w i h s; omega
    have r1 : j<r+i := by
      apply Nat.lt_of_not_ge; intro y
      have := v i y; omega
    unfold D; omega
  obtain ⟨h,z⟩ := bad.resolve_left o
  obtain ⟨j,_,l,p⟩ := popPoint (show pop (C a P) 0 a≠0 by unfold cs at z; omega)
  have e : left a (cut a c P (2*a+j)) (m-1)=left a P (m-1) :=
    popEq fun _ _ h=>skipC (by omega) (by omega)
  have := keepB (a:=a) (P:=P) (c:=c) (x:=2*a+j) (by omega)
  have := changeC (c:=c) l p
  exact ⟨_,p,f.up g (by omega),vanish g f k (by omega) p,by omega,by omega,by omega⟩

theorem shelterLoss (g : F a c r d m s) (h : shelter a c r d m P) :
    lost a c d m P := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  refine closeFamily (I:=shelter a c r d m) h ⟨3*a,fun _ p=>h.1.lim p⟩
    (fun Q k=>shut (i:=m-1) (by omega) (by omega) (k.1.base _ (by omega))) ?_
  rintro Q ⟨f,k,l,e,t⟩ x w
  by_cases b : x<a
  · by_cases u : x≤d+1
    · exact False.elim (k _ u w)
    have v : a-3≤x := (f.row.1 _ w.1).resolve_left (by omega)
    exact False.elim ((recursion.mp w.2).2 ⟨_,f.replyEnd g l v b w.1⟩)
  have y := f.up g (x:=x) (by omega)
  have quiet : hush a c d m (cut a c Q x) := fun i _ z=>(recursion.mp w.2).2 ⟨i,z⟩
  apply y.repair g quiet
  by_cases u : x<2*a
  · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt b)
    have z := dropB (a:=a) (x:=i) (P:=Q) (c:=c) (by omega) w.1; omega
  have := f.lim w.1
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt u)
  have s0 : left a (cut a c Q (2*a+i)) (m-1)=left a Q (m-1) :=
    popEq fun _ _ h=>skipC (by omega) (by omega)
  have := changeC (a:=a) (x:=i) (P:=Q) (c:=c) (by omega) w.1; omega

#print axioms shelterLoss

end
end EvenG

-- GYEnd
namespace EvenG
open Interval Layers EvenH
noncomputable section
variable {a c r d x y b i j l k t v z n m s q u w p : Nat} {P Q : Board}

theorem middleEnd (g : F a c r d m s) (f : Full a c d P)
    (u : ∀ j, j<m-1 → T a P j) (v : ∀ j, r≤j → j<a-2 → T a P j) :
    win a c d m P (a-2) ↔ bs a P 0 (a-2)%2=0 ∧ cs a P (r-2) (a-2)%2=0 := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  let Q := cut a c P (a-2)
  have h : Stage a c r d Q := Ystart g f
  have b : bs a Q 0 a=bs a P 0 (a-2) := by
    apply Gap.intervalPop _ _ (by omega) (by omega)
    intro j l k; exact and_congr_right fun _=>by unfold D; omega
  have t : cs a Q 0 a=cs a P (r-2) (a-2) := by
    apply Gap.intervalPop _ _ (by omega) (by omega)
    intro j l k; exact and_congr_right fun _=>by unfold D; omega
  have lf (i) (w : i≤m-1) : left a Q i=i := by
    unfold left
    rw [popfull (fun j _ l=>show T a Q j from ⟨u _ (by omega),by unfold D; omega⟩),Nat.sub_zero]
  have bf (i) (w : i<m-1) : right a r Q i=a-2-(r+i) := by
    have z : right a r Q i=pop (fun _=>True) (r+i) (a-2) := by
      apply Gap.intervalPop _ _ (by omega) (by omega)
      intro j l k
      exact ⟨fun p=>⟨True.intro,l,h.far _ k p⟩,
        fun p=>⟨v _ (by omega) p.2.2,by have := p.2.2; unfold D; omega⟩⟩
    rw [z,popfull (fun _ _ _=>True.intro)]
  have e : left a Q (m-1)%2=0 := by rw [lf _ (by omega)]; omega
  have z : hush a c d m Q := by
    intro i l p
    obtain ⟨k,j,s⟩ := h.alert g l p
    have := lf i k
    have := bf i (by omega); omega
  rw [win,goodAt,and_iff_right (f.2.1 _ (by omega) (.inr (by omega))),←b,←t]
  constructor
  · intro w
    apply Classical.byContradiction; intro y
    obtain ⟨j,p,q⟩ := h.repair g z (by omega)
    exact (recursion.mp w).2 ⟨_,p,shelterLoss g q⟩
  exact fun p=>shelterLoss g ⟨h,z,e,p⟩

#print axioms middleEnd

end
end EvenG

end Twenty
