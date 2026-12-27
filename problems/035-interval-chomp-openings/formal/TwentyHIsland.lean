import TwentyHEvenClear
namespace Twenty
open _root_.EvenH
-- HChoice
namespace EvenH
open Interval Layers
open EvenBase (triple)
noncomputable section
variable {a c r d x y b i j l k t v z n : Nat} {P Q : Board}
variable {m s q : Nat}

def choiceX (a d m : Nat) (P : Board) (i : Nat) :=
  ((P a ∧ i%2=1 ∧ (Rn d m P + if i=1 then 1 else 0)%2=0) ∨
    (¬P a ∧ 2≤i ∧ i%2=0 ∧ Rn d m P%2=0)) ∧ spanT a m i P%2=0

theorem xMoves (g : FieldG a c r d m s) (f : Crown a c d m P) (h : i<m) :
    goodAt a c (clue a m) P i ↔ choiceX a d m P i := by
  unfold choiceX
  by_cases w : P a
  · by_cases o : i%2=1
    · rw [oddX g f w h o]; simp only [w,o,true_and,not_true_eq_false,false_and,or_false]
    have e := invalidX g f h (z:=0) (by omega) (iff_of_true w rfl) (by omega)
    exact iff_of_false (fun t=>(recursion.mp t.2).1 e)
      (fun y=>y.1.elim (fun z=>o z.2.1) (fun z=>z.1 w))
  by_cases o : 2≤i ∧ i%2=0
  · rw [evenX g f w h o.1 o.2]
    simp only [w,o.1,o.2,true_and,not_false_eq_true,false_and,false_or]
  have e := invalidX g f h (z:=1) (by omega) (iff_of_false w (by decide)) (by omega)
  exact iff_of_false (fun t=>(recursion.mp t.2).1 e)
    (fun y=>y.1.elim (fun z=>w z.1) (fun z=>o ⟨z.2.1,z.2.2.1⟩))

theorem crownMove (g : FieldG a c r d m s) (f : Crown a c d m P) (l : m<x) :
    Crown a c d m (cut a c P x) ↔ x≠a-1 ∧ (x≤a ∨ a+m<x) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  constructor
  · intro w; refine ⟨fun e=>w.pin.2 (.inl e),?_⟩
    by_cases k : x≤a
    · exact .inl k
    right; apply Nat.lt_of_not_ge; intro h
    exact (w.band (x-a) (by omega) (by omega)).2 (.inl (by omega))
  rintro ⟨e,t⟩
  by_cases b : x≤a
  · refine ⟨f.row.cutAt (by omega),fun j h=>(before (by omega)).mpr (f.full j h),
      ⟨f.pin,by unfold D; omega⟩,?_⟩
    intro j k h
    exact ⟨f.band j k h,by unfold D; omega⟩
  exact crownRight g f (by omega) (by omega)

end
end EvenH

-- HSolo
namespace EvenH
open Interval Layers
open EvenBase (triple)
noncomputable section
variable {a c r d x y b i j l k t v z n : Nat} {P Q : Board}
variable {m s q : Nat}

theorem oneRow {A I : Mark} {u : Nat} (h : I P) (f : bounded P) (size : u≤l+a)
    (quiet : ∀ Q, I Q → ¬A Q)
    (only : ∀ Q, I Q → ∀ x, goodAt a c A Q x → l≤x ∧ x<u)
    (step : ∀ Q, I Q → ∀ x, l≤x → x<u → Q x → I (cut a c Q x)) :
    Loss a c A P ↔ pop P l u%2=0 := by
  have w : Clearing a c A I (span l u) (fun _=>False) u := by
    refine ⟨?_,?_,?_,quiet,fun Q e x p=>.inl (only Q e x p),?_,?_⟩
    · intro x v; exact v.elim (fun t=>t.2) False.elim
    · rintro x y (⟨⟨b,h⟩,⟨s,k⟩⟩|⟨z,_⟩) v
      · unfold D at v; omega
      exact False.elim z
    · intro x y p; exact False.elim p
    · intro Q e x v; have t := v.resolve_right (fun p=>p)
      exact step Q e x t.1 t.2
    intro Q e x q; exact False.elim q
  rw [w.loss h f,tallySpan _ (Nat.le_refl _),
    show tally u (fun _=>False) P=0 from pop0 (fun _ _ _ q=>q.1),and_iff_left (by decide)]

structure Stump (a c d m : Nat) (P : Board) extends Crown a c d m P where
  gone : ¬P a
  odd : Rn d m P%2=1
  cap : ∀ x, P x → x<a+d+1

theorem Stump.stay (g : FieldG a c r d m s) (f : Stump a c d m P)
    (l : a+m<x) : Stump a c d m (cut a c P x) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  exact ⟨crownRight g f.toCrown (by omega) l,fun t=>f.gone t.1,
    by rw [Rkeep g (.inr (by omega))]; exact f.odd,fun y p=>f.cap _ p.1⟩

theorem Stump.only (g : FieldG a c r d m s) (f : Stump a c d m P)
    (w : goodAt a c (clue a m) P x) : a+m+1≤x ∧ x<a+d+1 := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  refine ⟨?_,f.cap _ w.1⟩
  rcases f.row.1 x w.1 with h|h|h
  · have v := ((xMoves g f.toCrown h).mp w).1
    exact False.elim (v.elim (fun q=>f.gone q.1) (fun q=>by have := f.odd; omega))
  · have p : ring d m x := h
    have v := (crownMove g f.toCrown (by have := p.1; omega : m<x)).mpr
      (by unfold ring at p; omega)
    apply False.elim; apply (recursion.mp w.2).2
    refine ⟨2,(xMoves g v (by omega : 2<m)).mpr ⟨.inr
      ⟨fun q=>f.gone q.1,by omega,by decide,by have := Rdrop g w.1 p; have := f.odd; omega⟩,?_⟩⟩
    unfold spanT
    rw [pop0 (by intro z l _ q; have := f.cap z q.1; omega)]
  apply Nat.le_of_not_gt; intro p
  exact f.gone ((f.toCrown.forbidden g w h (by omega)) ▸ w.1)

theorem stumpLoss (g : FieldG a c r d m s) (f : Stump a c d m P) :
    Loss a c (clue a m) P ↔ pop P (a+m+1) (a+d+1)%2=0 := by
  have := g.eq; have := g.len; have := g.step
  exact oneRow (I:=Stump a c d m) f ⟨_,f.cap⟩ (by omega)
    (fun _ y=>y.toCrown.quiet g) (fun _ y _ p=> y.only g p)
    (fun _ y _ l _ _=> y.stay g (by omega))

end
end EvenH

-- HRing
namespace EvenH
open Interval Layers
open EvenBase (triple)
noncomputable section
variable {a c r d x y b i j l k t v z n : Nat} {P Q : Board}
variable {m s q : Nat}

/-- A board following the deletion of W₀. -/
structure Shore (a c d m : Nat) (P : Board) extends Crown a c d m P where
  gone : ¬P a
  stretch : ∀ x, ring d m x → P x
  roof : ∀ x, P x → x<2*a ∨ 3*a-m≤x ∧ x<3*a

def depth (a m : Nat) (P : Board) (i : Nat) := pop P (a+m+1) (a+m+1+i)

theorem Shore.even (g : FieldG a c r d m s) (f : Shore a c d m P) : Rn d m P%2=0 := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  unfold Rn; rw [popfull (fun j l u=>f.stretch _ ⟨l,u⟩)]; omega

theorem Shore.stay (g : FieldG a c r d m s) (f : Shore a c d m P)
    (l : a+m<x) : Shore a c d m (cut a c P x) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  exact ⟨crownRight g f.toCrown (by omega) l,fun t=>f.gone t.1,
    fun j h=>(before (by have := h.2; omega)).mpr (f.stretch _ h),fun y p=>f.roof y p.1⟩

theorem Shore.rMove (g : FieldG a c r d m s) (f : Shore a c d m P)
    (h : ring d m x) : goodAt a c (clue a m) P x ↔ depth a m P (x-(m+1))%2=0 := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have p := f.stretch _ h
  have := h.1; have := h.2
  have v : Stump a c d m (cut a c P x) := by
    refine ⟨(crownMove g f.toCrown (by omega)).mpr (by omega),fun q=>f.gone q.1,?_,?_⟩
    · have := Rdrop g p h; have := f.even g; omega
    intro y t; have := f.roof y t.1; have := t.2; unfold D at this; omega
  rw [goodAt,and_iff_right p,stumpLoss g v,depth]
  have e : pop (cut a c P x) (a+m+1) (a+d+1)=pop P (a+m+1) (a+m+1+(x-(m+1))) := by
    apply Gap.intervalPop P _ (by omega) (by omega)
    intro y l u; exact and_congr_right fun _=>by unfold D; omega
  rw [e]

theorem Shore.xMove (g : FieldG a c r d m s) (f : Shore a c d m P) (h : i<m) :
    goodAt a c (clue a m) P i ↔ 2≤i ∧ i%2=0 ∧ pop P (2*a-m+i) (2*a)%2=0 := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have v : spanT a m i P=pop P (2*a-m+i) (2*a) := by
    unfold spanT; rw [Gap.add _ (j:=2*a) (by omega) (by omega),pop0 (l:=2*a)
      (by intro y l u p; have := f.roof y p; omega),Nat.add_zero]
  rw [xMoves g f.toCrown h,choiceX,v,or_iff_right (fun w=>f.gone w.1),
    and_iff_right f.gone,and_iff_left (f.even g),and_assoc]

end
end EvenH

-- HBank
namespace EvenH
open Interval Layers
open EvenBase (triple)
noncomputable section
variable {a c r d x y b i j l k t v z n : Nat} {P Q : Board}
variable {m s q : Nat}

structure Bank (a c d m : Nat) (P : Board) extends Shore a c d m P where
  odd : depth a m P (m-1)%2=1
  hole : ∀ j, a+2*m≤j → j<a+d+1 → ¬P j
  high : ∀ j, 2*a-m+2≤j → j<2*a → P j

theorem Bank.cap (g : FieldG a c r d m s) (f : Bank a c d m P) (x) (p : P x) : x<2*a := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  rcases f.roof x p with h|h
  · exact h
  have v := f.row.2.2 x p (a+2*m) (.inr (.inr (by omega))) (by unfold D; omega)
  exact False.elim (f.hole _ (by omega) (by omega) v)

theorem Bank.stay (g : FieldG a c r d m s) (f : Bank a c d m P)
    (l : a+d+1≤x) (u : x<2*a-m+2) : Bank a c d m (cut a c P x) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  refine ⟨f.toShore.stay g (by omega),?_,fun j l h p=>f.hole j l h p.1,
    fun j l h=>⟨f.high _ l h,by unfold D; omega⟩⟩
  unfold depth
  rw [popEq (Q:=P) (fun j _ h=>before (by omega))]
  exact f.odd

theorem Bank.noR (g : FieldG a c r d m s) (f : Bank a c d m P) (v : ring d m x) :
    ¬goodAt a c (clue a m) P x := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have := v.1; have := v.2
  rw [f.toShore.rMove g v,depth,Gap.add _ (j:=a+2*m) (by omega) (by omega),
    pop0 (l:=a+2*m) (fun j l h=>f.hole j l (by omega)),Nat.add_zero]
  have t := f.odd
  unfold depth at t; rw [show a+m+1+(m-1)=a+2*m by omega] at t; omega

theorem Bank.noX (g : FieldG a c r d m s) (f : Bank a c d m P) (v : i<m) :
    ¬goodAt a c (clue a m) P i := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  rw [f.toShore.xMove g v]
  rintro ⟨l,h,w⟩
  rw [popfull (fun j b u=>f.high j (by omega) u)] at w; omega

theorem Bank.low (g : FieldG a c r d m s) (f : Bank a c d m P)
    (p : P x) (l : a+m+1≤x) (u : x<a+2*m) :
    goodAt a c (clue a m) (cut a c P x) (2*m) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  rw [(f.toShore.stay g (by omega)).rMove g ⟨by omega,by omega⟩,depth,
    show a+m+1+(2*m-(m+1))=a+2*m by omega]
  have t := f.odd
  unfold depth at t; rw [show a+m+1+(m-1)=a+2*m by omega] at t
  have q := popDrop (Q:=cut a c P x) l u p
    (fun y b h=>and_congr_right fun _=>by unfold D; omega)
  omega

theorem Bank.top (g : FieldG a c r d m s) (f : Bank a c d m P)
    (p : P x) (l : 2*a-m+2≤x) (u : x<2*a) :
    goodAt a c (clue a m) (cut a c P x) 2 := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  rw [(f.toShore.stay g (by omega)).xMove g (by omega)]
  have t := popDrop (Q:=cut a c P x) l u p
    (fun y b h=>and_congr_right fun _=>by unfold D; omega)
  rw [popfull (P:=P) f.high] at t
  omega

end
end EvenH

-- HBankLoss
namespace EvenH
open Interval Layers
open EvenBase (triple)
noncomputable section
variable {a c r d x y b i j l k t v z n : Nat} {P Q : Board}
variable {m s q : Nat}

theorem Bank.only (g : FieldG a c r d m s) (f : Bank a c d m P)
    (w : goodAt a c (clue a m) P x) : a+d+1≤x ∧ x<2*a-m+2 := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have none := (recursion.mp w.2).2
  have v := f.cap g x w.1
  rcases f.row.1 x w.1 with h|h|h
  · exact False.elim (f.noX g h w)
  · exact False.elim (f.noR g h w)
  by_cases l : x<a+(m+1)
  · have t := f.toCrown.forbidden g w h l
    exact False.elim (f.gone (t ▸ w.1))
  by_cases u : x<a+2*m
  · exact False.elim (none ⟨_,f.low g w.1 (by omega) u⟩)
  by_cases q : x<2*a-m+2
  · exact ⟨Nat.le_of_not_gt (fun z=>f.hole _ (by omega) z w.1),q⟩
  exact False.elim (none ⟨_,f.top g w.1 (by omega) v⟩)

theorem bankLoss (g : FieldG a c r d m s) (f : Bank a c d m P) :
    Loss a c (clue a m) P ↔ pop P (a+d+1) (2*a-m+2)%2=0 :=
  oneRow (I:=Bank a c d m) f ⟨_,f.cap g⟩ (by have := g.room; have := g.big; have := g.step; omega)
    (fun _ v=>v.toCrown.quiet g) (fun _ v _ p=>v.only g p)
    (fun _ v _ l u _=>v.stay g l u)

theorem Shore.required (g : FieldG a c r d m s) (f : Shore a c d m P)
    (h : ∀ j, 2*a-m+3≤j → j<2*a → P j) (w : Loss a c (clue a m) P) :
    Bank a c d m P := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have no := (recursion.mp w).2
  have odd (y) (l : a+2*m≤y) (u : y≤a+d+1) : pop P (a+m+1) y%2=1 := by
    have v : ring d m (y-a) := ⟨by omega,by omega⟩
    have e : ¬goodAt a c (clue a m) P (y-a) := fun t=>no ⟨_,t⟩
    rw [f.rMove g v,depth,show a+m+1+(y-a-(m+1))=y by omega] at e; omega
  refine ⟨f,?_,?_,?_⟩
  · unfold depth; exact odd _ (by omega) (by omega)
  · intro j l u p
    have y := odd j l (by omega)
    have t := odd (j+1) (by omega) (by omega)
    rw [pop,bit1 p,ite_eq_left (by omega)] at t; omega
  intro j l u
  by_cases v : 2*a-m+3≤j
  · exact h j v u
  apply Classical.byContradiction; intro n
  apply no; refine ⟨2,(f.xMove g (by omega : 2<m)).mpr ⟨by omega,by omega,?_⟩⟩
  rw [Gap.add _ (j:=2*a-m+3) (by omega) (by omega),popfull h,
    pop0 (by intro y a1 b1; rw [show y=j by omega]; exact n)]
  omega

#print axioms bankLoss

end
end EvenH

-- HBridge
namespace EvenH
open Interval Layers
open EvenBase (triple)
noncomputable section
variable {a c r d x y b i j l k t v z n : Nat} {P Q : Board}
variable {m s q : Nat}

def inner (a d : Nat) := hole (d+2) (a-3)
def bell (d m : Nat) (P : Board) :=
  pop P 0 (m-1)%2=1 ∧ (∀ j, m-1≤j → j<d-m → ¬P j) ∧
  pop P (d-m) (d+1)%2=0 ∧ P (d+1)

abbrev FullZ (a c d m : Nat) := Frozen a c (line a d m) (a+m+1) (inner a d)
abbrev shiftZ (a d m : Nat) (P : Board) := slide (a+m+1) (inner a d) P

theorem FullZ.head (_g : FieldG a c r d m s) (f : FullZ a c d m P) :
    Crown a c d m P :=
  ⟨⟨f.1.1,by intro; omega,f.1.2.2⟩,
    fun j h=>f.1.2.1 _ (by omega) (.inl h),
    f.1.2.1 _ (by omega) (.inr (.inr (by omega))),
    fun _ _ u=>f.1.2.1 _ (by omega) (.inr (.inr (by omega)))⟩

theorem FullZ.pivot (f : FullZ a c d m P) : P a :=
  f.1.2.1 a (by omega) (.inr (.inr (by omega)))

theorem FullZ.ringLive (g : FieldG a c r d m s) (f : FullZ a c d m P)
    (h : ring d m x) : P x := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  exact f.1.2.1 x (by have := h.2; omega) (.inr (.inl h))

theorem FullZ.long (g : FieldG a c r d m s) (f : FullZ a c d m P)
    (l : 2*a-m+3≤x) (h : x<2*a+m-2) : P x := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  refine f.2 _ (.inr (.inr (by omega))) ?_
  rintro ⟨j,t,e⟩; unfold inner hole at t; omega

theorem FullZ.after (g : FieldG a c r d m s) (f : FullZ a c d m P) :
    Shore a c d m (cut a c P a) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  refine ⟨(crownMove g (f.head g) (by omega)).mpr (by omega),
    fun v=>v.2 (.inl rfl),?_,?_⟩
  · intro x h; exact (before (by have := h.2; omega)).mpr (f.ringLive g h)
  intro x p; have := p.2; unfold D at this; omega

theorem FullZ.rest (g : FieldG a c r d m s) (f : FullZ a c d m P)
    (x) (l : 2*a-m+3≤x) (u : x<2*a) : cut a c P a x := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  exact ⟨f.long g l (by omega),by unfold D; omega⟩

theorem earlyBit (g : FieldG a c r d m s) (u : j<d+2) :
    shiftZ a d m P j ↔ cut a c P a (a+m+1+j) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  unfold shiftZ slide
  rw [and_iff_right (show inner a d j from .inl u),cut,and_iff_left (by unfold D; omega)]

theorem earlyCount (g : FieldG a c r d m s) (u : t≤d+2) :
    pop (shiftZ a d m P) l t=pop (cut a c P a) (a+m+1+l) (a+m+1+t) := by
  rw [offsetPop]
  exact popEq (fun j _ h=>earlyBit g (by omega))

end
end EvenH

-- HBell
namespace EvenH
open Interval Layers
open EvenBase (triple)
noncomputable section
variable {a c r d x y b i j l k t v z n : Nat} {P Q : Board}
variable {m s q : Nat}

theorem pivotWin (g : FieldG a c r d m s) (f : FullZ a c d m P) :
    goodAt a c (clue a m) P a ↔ bell d m (shiftZ a d m P) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have v := f.after g
  rw [goodAt,and_iff_right f.pivot,bell,earlyCount g (by omega),earlyCount g (by omega),
    earlyBit g (by omega),show a+m+1+(d-m)=a+d+1 by omega,
    show a+m+1+(d+1)=2*a-m+2 by omega]
  constructor
  · intro w
    have t := v.required g (f.rest g) w
    refine ⟨t.odd,?_,(bankLoss g t).mp w,t.high _ (by omega) (by omega)⟩
    intro j l h q; exact t.hole _ (by omega) (by omega) ((earlyBit g (by omega)).mp q)
  rintro ⟨o,z,e,p⟩
  refine (bankLoss g ⟨v,o,?_,?_⟩).mpr e
  · intro y l h q
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show a+m+1≤y by omega)
    exact z j (by omega) (by omega) ((earlyBit g (by omega)).mpr q)
  intro y l h
  by_cases n : y=2*a-m+2
  · exact n.symm ▸ p
  exact f.rest g _ (by omega) h

theorem FullZ.parity (g : FieldG a c r d m s) (f : FullZ a c d m P) : Rn d m P%2=0 := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  unfold Rn; rw [popfull (fun j l u=>f.ringLive g ⟨l,u⟩)]; omega

theorem FullZ.tip (g : FieldG a c r d m s) (f : FullZ a c d m P)
    (l : 3≤i) (u : i≤m-2) : spanT a m i P=m := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  unfold spanT
  rw [popfull (fun _ v w=>f.long g (by omega) (by omega))]; omega

theorem FullZ.noX (g : FieldG a c r d m s) (f : FullZ a c d m P)
    (h : i<m) : ¬goodAt a c (clue a m) P i := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have := f.parity g
  rw [xMoves g (f.head g) h,choiceX]
  rintro ⟨⟨_,o,p⟩|⟨q,_⟩,t⟩
  · split at p
    · omega
    rw [f.tip g (by omega) (by omega)] at t; omega
  exact q f.pivot

theorem FullZ.noR (g : FieldG a c r d m s) (f : FullZ a c d m P)
    (h : ring d m x) : ¬goodAt a c (clue a m) P x := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have := h.1; have := h.2
  have u := (crownMove g (f.head g) (x:=x) (by omega)).mpr (by omega)
  intro w; apply (recursion.mp w.2).2
  refine ⟨1,(oddX g u ⟨f.pivot,by unfold D; omega⟩ (by omega) (by decide : 1%2=1)).mpr ⟨?_,?_⟩⟩
  · have := Rdrop g w.1 h; have := f.parity g; rw [ite_eq_left rfl]; omega
  unfold spanT
  rw [pop0 (by intro j l v q; exact q.2 (rowsForce g (i:=1) (by omega) h ⟨l,v⟩))]

end
end EvenH

-- HIsland
namespace EvenH
open Interval Layers
open EvenBase (triple)
noncomputable section
variable {a c r d x y b i j l k t v z n : Nat} {P Q : Board}
variable {m s q : Nat}

theorem FullZ.reacts (g : FieldG a c r d m s) (f : FullZ a c d m P)
    (l : 2*a-m+3≤x) (h : x<2*a+m-2) :
    ∃ i, i<m ∧ goodAt a c (clue a m) (cut a c P x) i := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have p := f.long g l h
  have t := crownRight g (f.head g) (x:=x) (by omega) (by omega)
  have k : cut a c P x a := (before (by omega)).mpr f.pivot
  have pick : ∃ i, 3≤i ∧ i≤m-2 ∧ i%2=1 ∧ 2*a-m+i≤x ∧ x<2*a+i := by
    by_cases z : x<2*a+3
    · exact ⟨3,by omega⟩
    exact ⟨m-2,by omega⟩
  obtain ⟨i,u,v,o,l',h'⟩ := pick
  refine ⟨i,by omega,(oddX g t k (by omega) o).mpr ⟨?_,?_⟩⟩
  · rw [Rkeep g (.inr (by omega)),ite_eq_right (by omega),Nat.add_zero]; exact f.parity g
  have eq := popDrop (Q:=cut a c P x) l' h' p (fun y b w=>and_congr_right fun _=>by unfold D; omega)
  have y := f.tip g u v
  unfold spanT at *; omega

theorem gateG (g : FieldG a c r d m s) :
    Local a c (clue a m) (line a d m) (a+m+1) (inner a d) (bell d m) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  constructor
  · intro P f
    change FullZ a c d m P at f
    rw [←show goodAt a c (clue a m) P a ↔ bell d m (slide (a+m+1) (inner a d) P)
      from pivotWin g f]
    refine ⟨?_,fun p=>.inr ⟨a,by omega,p⟩⟩
    rintro (t|⟨x,l,p⟩)
    · exact False.elim ((f.head g).quiet g t)
    rcases f.1.1 _ p.1 with h|h|h
    · exact False.elim (f.noX g h p)
    · exact False.elim (f.noR g h p)
    have z := (f.head g).forbidden g p h (by omega); subst x; exact p
  intro P f i h _
  change FullZ a c d m P at f
  unfold inner hole at h
  obtain ⟨j,u,p⟩ := f.reacts g (x:=a+m+1+i) (by omega) (by omega)
  exact .inr ⟨j,by omega,p⟩

theorem toG (g : FieldG a c r d m s) (x : Nat) :
    Physical.start a c x ↔
      ∃ j, x=8*a-2*c+j ∧ goodAt a c (bell d m) (inner a d) j := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have a0 : ¬clue a m (line a d m) := by
    have f : Crown a c d m (line a d m) :=
      ⟨whole ..,fun _ l=>.inl l,.inr (.inr (by omega)),fun _ _ _=>.inr (.inr (by omega))⟩
    exact f.quiet g
  have b0 : ¬bell d m (inner a d) := by
    intro t
    exact t.2.1 (m-1) (by omega) (by omega) (.inl (by omega))
  rw [g.toFrame.drop]
  have e (j : Nat) := (gateC g).openings (fun _ h=>.inr (.inr (by omega)))
    (fun _ _=>.inr (by omega)) a0 j
  have v (j : Nat) := (gateG g).openings (fun _ h=>.inr (by omega))
    (fun _ _=>.inr (.inr (by omega))) b0 j
  simp only [e,v]
  constructor
  · rintro ⟨i,u,k,l,j,t,w⟩; exact ⟨j,by omega,w⟩
  rintro ⟨j,h,w⟩
  exact ⟨2*a+s+(a+m+1+j),by omega,a+m+1+j,rfl,j,rfl,w⟩

#print axioms gateG
#print axioms toG

end
end EvenH

end Twenty
