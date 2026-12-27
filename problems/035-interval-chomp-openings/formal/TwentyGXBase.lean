import TwentyBothB
namespace Twenty
open _root_.EvenH
-- GCZone
namespace EvenG
open Interval Layers EvenH
noncomputable section
variable {a c r d x y b i j l k t v z n m s q u w p : Nat} {P Q : Board}

/-- Remaining board at C_d. The edge case keeps a second fixed interval. -/
def coast (a d m : Nat) : Board := fun i =>
  i<m-2 ∨ 2*m-2≤i ∧ (d≠2*m ∨ i<2*m+2 ∨ a-1≤i)

abbrev Seal (a c d m : Nat) := Frozen a c (inner a d) (2*a+d) (coast a d m)

theorem Seal.low (_g : FieldG a c r d m s) (f : Seal a c d m P) :
    Stock a c d m P :=
  ⟨⟨f.1.1,fun _ l=>f.1.2.1 _ (by omega),f.1.2.2⟩,
    fun _ h=>f.1.2.1 _ (by omega) (.inr (by omega)),
    fun _ h _=>f.1.2.1 _ (by omega) (.inr (by omega))⟩

theorem Seal.base (g : F a c r d m s) (f : Seal a c d m P) : C a P 0 := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  exact f.1.2.1 _ (by omega) (.inr (by omega))

theorem Seal.mid (g : F a c r d m s) (f : Seal a c d m P) : heldX a r P := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  intro j l h
  refine f.2 _ (.inr (by omega)) ?_
  rintro ⟨i,t,e⟩; unfold coast at t; omega

theorem Seal.earlyW (g : F a c r d m s) (f : Seal a c d m P) (h : d=2*m)
    (j : Nat) (l : 2≤j) (u : j<d-1) : E3 a P j := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  refine f.2 _ (.inr (by omega)) ?_
  rintro ⟨i,t,e⟩; unfold coast at t; omega

theorem Seal.quiet (g : F a c r d m s) (f : Seal a c d m P) : ¬baseWin a c d m P := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  rintro ⟨x,h,w⟩
  have e := (((f.low g).check g h).mp w).2
  unfold cs at e; rw [popfull (f.mid g)] at e; omega

theorem Seal.midHit (g : F a c r d m s) (f : Seal a c d m P)
    (l : r-2≤j) (h : j<a-2) :
    baseWin a c d m (cut a c P (2*a+j)) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have w := f.low g
  have t : Stock a c d m (cut a c P (2*a+j)) :=
    ⟨w.front.cutAt (by omega),fun i h=>(skipC (by omega) h).mpr (w.full i h),
      fun i u z=>(before (by omega)).mpr (w.stock i u z)⟩
  refine ⟨a-2,by omega,(t.check g (by omega)).mpr ⟨rfl,?_⟩⟩
  have e : cs a (cut a c P (2*a+j)) (r-2) (a-2)+1=cs a P (r-2) (a-2) := by
    apply popDrop l h (f.mid g _ l h)
    intro z _ v; exact and_congr_right fun _=>by unfold D; omega
  unfold cs at *; rw [popfull (P:=C a P) (f.mid g)] at e; omega
end
end EvenG

-- GCZoneD
namespace EvenG
open Interval Layers EvenH
noncomputable section
variable {a c r d x y b i j l k t v z n m s q u w p : Nat} {P Q : Board}

theorem lowB (g : FieldG a c r d m s) (k : Stock a c d m P) (e : d=2*m)
    (l : d+2≤m+i) (h : i<d) (o : i%2=1) :
    win a c d m P (a+i) ↔ ds a P (i-m) i%2=0 := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  rw [edgeWindow g k e l (by omega) (.inl o),show min i d=i by omega,
    show max (i-m) i=i by omega,show cs a P i i=0 from pop0 (by intro; omega),
    Nat.zero_add,show ds a P i i=0 from pop0 (by intro; omega),and_iff_left (by decide)]

theorem Seal.lowFails (g : F a c r d m s) (f : Seal a c d m P)
    (h : i≤d) : ¬win a c d m P (a+i) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  intro w
  have v := (EvenG.listB g (f.low g) (by omega)).mp w
  have := v.1; have := v.2.2.1
  by_cases e : d=2*m
  · have t := (lowB g (f.low g) e (by omega) (by omega) (by omega)).mp w
    unfold ds at t; rw [popfull (fun j l h=>f.earlyW g e j (by omega) (by omega))] at t; omega
  have y := ((standardWindow g (f.low g) e v.1 v.2.1 v.2.2.1).mp w).1
  have b : P (2*a) := by simpa only [C, Nat.add_zero] using f.base g
  rw [bit1 b,show min i d=i by omega,show cs a P i i=0 from pop0 (by intro; omega)] at y
  omega

theorem Seal.lowHit (g : F a c r d m s) (f : Seal a c d m P) (e : d=2*m)
    (l : 2≤j) (h : j<d-1) :
    ∃ i, i<a ∧ win a c d m (cut a c P (3*a+j)) (a+i) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  let i := max (m+2) (j+1+j%2)
  have b : d+2≤m+i ∧ i<d ∧ i%2=1 ∧ i-m≤j ∧ j<i := by unfold i; omega
  have w := f.low g
  have t : Stock a c d m (cut a c P (3*a+j)) :=
    ⟨w.front.cutAt (by omega),fun y h=>(skipC (by omega) h).mpr (w.full y h),
      fun y h z=>(before (by omega)).mpr (w.stock y h z)⟩
  refine ⟨i,by omega,(lowB g t e (by omega) (by omega) (by omega)).mpr ?_⟩
  have y : ds a (cut a c P (3*a+j)) (i-m) i+1=ds a P (i-m) i := by
    apply popDrop (by omega) (by omega) (f.earlyW g e j l h)
    intro z _ v; exact and_congr_right fun _=>by unfold D; omega
  unfold ds at *
  rw [popfull (P:=E3 a P) (fun z u t=>f.earlyW g e z (by omega) (by omega))] at y; omega
end
end EvenG

-- GCZoneLow
namespace EvenG
open Interval Layers EvenH
noncomputable section
variable {a c r d x y b i j l k t v z n m s q u w p : Nat} {P Q : Board}

theorem Seal.localZero (g : F a c r d m s) (f : Seal a c d m P) (e : d≠2*m) :
    win a c d m (cut a c P (2*a)) (a+(d-1)) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have w := f.low g
  have t : Stock a c d m (cut a c P (2*a)) :=
    ⟨w.front.cutAt (by omega),fun y h=>(skipC (by omega) h).mpr (w.full y h),?_⟩
  · rw [standardWindow g t e (by omega) (by omega) (.inl (by omega)),
      bit0 (fun y=>y.2 (.inl rfl)),show min (d-1) d=d-1 by omega]
    unfold cs ds
    rw [pop0 (l:=d-1) (r:=d-1) (by intro; omega),
        pop0 (P:=E3 a (cut a c P (2*a))) (by
          intro z l h p; exact p.2 (by unfold D; omega))]
    decide
  intro y h z
  exact ⟨w.stock _ h z,by unfold D; omega⟩

theorem Seal.guardC (g : F a c r d m s) (f : Seal a c d m P) (u : j<d) :
    ¬lost a c d m (cut a c P (2*a+j)) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have w := f.low g
  by_cases p : 1≤j
  · exact (coverPoint g w.front (k:=d) (fun i h=>w.full _ (by omega))
      (fun i l h=>w.stock _ h (.inl l)) (by omega) (by omega) (by omega) p u).blocks
  rw [show j=0 by omega,Nat.add_zero]
  by_cases e : d=2*m
  · exact (edgeGuard g e (w.ready g) (fun i h=>w.stock i (by omega) (.inr e))).blocks
  exact fun v=>(recursion.mp v).2 ⟨_,f.localZero g e⟩
end
end EvenG

-- GCWindow
namespace EvenG
open Interval Layers EvenH
noncomputable section
variable {a c r d x y b i j l k t v z n m s q u w p : Nat} {P Q : Board}

def lead (m : Nat) (P : Board) (t : Nat) := pop P 0 (min t (m-2)) + (t-(m-2))
def swath (a m : Nat) (P : Board) (t : Nat) := pop P (a+t-m) (a+t)
def deep (a m : Nat) (P : Board) (t : Nat) := lead m P t%2=1 ∧ swath a m P t%2=0
def shallow (a m : Nat) (P : Board) (t : Nat) :=
  lead m P t%2=(t+J a P)%2 ∧ Wn a P 0 t%2=0
def wake (a d m : Nat) : Mark := fun P =>
  ∃ t, 1≤t ∧ t<m ∧ (if d=2*m then shallow a m P t else deep a m P t)

abbrev shore (a d m : Nat) (P : Board) := slide (2*a+d) (coast a d m) P

theorem Seal.head (g : F a c r d m s) (f : Seal a c d m P) (u : t<m) :
    cs a P d (d+t)=lead m (shore a d m P) t := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  unfold cs lead
  rw [Gap.add _ (j:=d+min t (m-2)) (by omega) (by omega),popfull (l:=d+min t (m-2))
    (r:=d+t) (fun j l u=>f.mid g j (by omega) (by omega)),show d+t-(d+min t (m-2))=t-(m-2) by omega]
  congr 1
  unfold C
  rw [←offsetPop,show 2*a+(d+min t (m-2))=2*a+d+min t (m-2) by omega,
    show pop P (2*a+d) (2*a+d+min t (m-2)) = pop P (2*a+d+0) (2*a+d+min t (m-2)) by rfl,
    offsetPop]
  apply popEq
  intro y _ h; exact (and_iff_right (show coast a d m y from .inl (by omega))).symm

theorem dFree (g : F a c r d m s) (e : d≠2*m) (h : 1≤t) :
    ds a P (d+t-m) (d+t)=swath a m (shore a d m P) t := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  unfold ds E3 swath
  rw [←offsetPop,show 3*a+(d+t-m)=2*a+d+(a+t-m) by omega,
    show 3*a+(d+t)=2*a+d+(a+t) by omega,offsetPop]
  apply popEq
  intro y v _
  exact (and_iff_right (show coast a d m y from .inr ⟨by omega,.inl e⟩)).symm

theorem dHigh (g : F a c r d m s) :
    ds a P (d+0) (d+t)=Wn a (shore a d m P) 0 t := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  unfold ds E3 Wn
  rw [←offsetPop,show 3*a+(d+0)=2*a+d+(a+0) by omega,
    show 3*a+(d+t)=2*a+d+(a+t) by omega,offsetPop]
  apply popEq
  intro y v _
  exact (and_iff_right (show coast a d m y from .inr ⟨by omega,.inr (.inr (by omega))⟩)).symm
end
end EvenG

-- GCWindowEdge
namespace EvenG
open Interval Layers EvenH
noncomputable section
variable {a c r d x y b i j l k t v z n m s q u w p : Nat} {P Q : Board}

theorem bitJ (g : F a c r d m s) :
    bit (E3 a P) (d-1)=J a (shore a d m P) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have e : shore a d m P (a-1) ↔ E3 a P (d-1) := by
    unfold shore slide E3
    rw [and_iff_right (show coast a d m (a-1) from .inr ⟨by omega,.inr (.inr (by omega))⟩),
      show 2*a+d+(a-1)=3*a+(d-1) by omega]
  unfold J
  by_cases w : E3 a P (d-1)
  · rw [bit1 w,bit1 (e.mpr w)]
  rw [bit0 w,bit0 (mt e.mp w)]

theorem Seal.prev (g : F a c r d m s) (f : Seal a c d m P) (e : d=2*m)
    (l : 0<t) (u : t<m) :
    ds a P (d+t-m) d = (m-t-1)+J a (shore a d m P) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  unfold ds
  rw [Gap.add _ (j:=d-1) (by omega) (by omega),
    popfull (fun j v h=>f.earlyW g e _ (by omega) h),
    show d-1-(d+t-m)=m-t-1 by omega,←bitJ g]
  congr 1
  have v := bitPop (E3 a P) (d-1)
  rw [show d-1+1=d by omega] at v; exact v

theorem Seal.high (g : F a c r d m s) (f : Seal a c d m P) (l : 1≤t) (h : t<m) :
    win a c d m P (a+(d+t)) ↔
    (if d=2*m then shallow a m (shore a d m P) t else deep a m (shore a d m P) t) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  split
  · rename_i e
    rw [edgeWindow g (f.low g) e (by omega) (by omega) (.inr (by omega)),
      show min (d+t) d=d by omega,show max (d+t-m) d=d+0 by omega,
      dHigh g,f.prev g e l h,f.head g h,shallow]
    omega
  rename_i e
  have b : P (2*a) := by simpa only [C, Nat.add_zero] using f.base g
  rw [standardWindow g (f.low g) e (by omega) (by omega) (.inr (by omega)),
    show min (d+t) d=d by omega,bit1 b,dFree g e l,f.head g h,deep]
  omega
end
end EvenG

-- GCSeal
namespace EvenG
open Interval Layers EvenH
noncomputable section
variable {a c r d x y b i j l k t v z n m s q u w p : Nat} {P Q : Board}

theorem Seal.reduced (g : F a c r d m s) (f : Seal a c d m P) :
    (bell d m P ∨ ∃ x, x<2*a+d ∧ win a c d m P x) ↔ wake a d m (shore a d m P) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have k := f.low g
  constructor
  · rintro (v|⟨x,h,w⟩)
    · exact False.elim (flag g k.front v)
    by_cases u : x<a
    · exact False.elim (f.quiet g ⟨_,u,w⟩)
    by_cases l : 2*a≤x
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le l
      exact False.elim (f.guardC g (j:=j) (by omega) w.2)
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt u)
    have y := (EvenG.listB g k (by omega)).mp w
    have := y.2.1
    have lo : d<i := Nat.lt_of_not_ge (fun t=>f.lowFails g t w)
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt lo)
    exact ⟨t,by omega,by omega,(f.high g (by omega) (by omega)).mp w⟩
  rintro ⟨t,l,h,v⟩
  exact .inr ⟨_,by show a+(d+t)<2*a+d; omega,(f.high g l h).mpr v⟩

theorem gateD (g : F a c r d m s) :
    Local a c (bell d m) (inner a d) (2*a+d) (coast a d m) (wake a d m) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  refine ⟨fun _ f=>Seal.reduced g f,?_⟩
  intro Q f j h _
  change Seal a c d m Q at f
  unfold coast at h
  by_cases k : j<2*m-2
  · have t := f.midHit g (j:=d+j) (by omega) (by omega)
    rw [show 2*a+(d+j)=2*a+d+j by omega] at t
    obtain ⟨x,u,w⟩ := t; exact .inr ⟨x,by omega,w⟩
  obtain ⟨i,l,v⟩ := f.lowHit g (j:=d+j-a) (by omega) (by omega) (by omega)
  rw [show 3*a+(d+j-a)=2*a+d+j by omega] at v
  exact .inr ⟨_,by show a+i<2*a+d; omega,v⟩

theorem fromD (g : F a c r d m s) :
    Local a c off (Physical.Board a c) (8*a-2*c+(2*a+d)) (coast a d m) (wake a d m) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  exact (fromG g).link (fun _ _=>.inr (by omega))
    (fun j _=>fullAfter g.grid.region (by omega) j) (by omega) (gateD g)

#print axioms fromD
end
end EvenG

-- GXBase
namespace EvenG
open Interval Layers EvenH
noncomputable section
variable {a c r d x y b i j l k t v z n m s q u w p : Nat} {P Q : Board}

abbrev Current (a c d m : Nat) := Front a c (coast a d m) 0
def shelf (r i : Nat) := if i=0 then r+2 else r+1

structure Crest (a c r d m : Nat) (P : Board) : Prop where
  free : d≠2*m
  front : Current a c d m P
  head : ∀ j, j<m-2 → P j
  full : ∀ z, r+1≤z → z<a+(m-2) → P z

structure Wash (a c r d m i : Nat) (P : Board) : Prop where
  free : d≠2*m
  front : Current a c d m P
  limit : i<m-2
  head : ∀ j, j<m-2 → (P j ↔ j≠i)
  full : ∀ z, shelf r i≤z → z<a+i → P z
  cap : ∀ z, P z → z<a+i ∨ 2*a-m+i≤z ∧ z<2*a+i

theorem leadFull (u : ∀ j, j<m-2 → P j) (h : t<m) : lead m P t=t := by
  unfold lead; rw [popfull (fun _ _ l=>u _ (by omega))]; omega

theorem leadDrop (g : F a c r d m s) (u : i<m-2) (p : P i) (h : t<m) :
    lead m (cut a c P i) t + (if i<t then 1 else 0) = lead m P t := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  unfold lead
  split
  · have y := popDrop (l:=0) (r:=min t (m-2)) (Q:=cut a c P i) (by omega)
      (by omega) p (by intro j _ w; exact and_congr_right fun _=>by unfold D; omega)
    omega
  rw [show pop (cut a c P i) 0 (min t (m-2))=pop P 0 (min t (m-2)) from
    popEq (by intro; intros; apply before; omega)]
  omega

theorem Crest.silent (g : F a c r d m s) (b : Crest a c r d m P) :
    ¬wake a d m P := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  rintro ⟨t,l,h,v⟩
  rw [ite_eq_right b.free,deep,leadFull b.head h,swath] at v
  have := v.1
  have := v.2
  rw [popfull (fun z j w=>b.full z (by omega) (by omega))] at this
  omega

theorem Crest.hit (g : F a c r d m s) (b : Crest a c r d m P)
    (h : i<m-2) : Wash a c r d m i (cut a c P i) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  refine ⟨b.free,b.front.cutAt (by omega),h,?_,?_,?_⟩
  · intro j k
    exact ⟨fun y=>by have := y.2; unfold D at this; omega,
      fun z=>⟨b.head _ k,by unfold D; omega⟩⟩
  · intro z l u; unfold shelf at l; split at l <;> exact ⟨b.full _ (by omega) (by omega),by unfold D; omega⟩
  intro z w; have := w.2; unfold D at this; omega
end
end EvenG

end Twenty
