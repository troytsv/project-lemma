import TwentyHClue
namespace Twenty
open _root_.EvenH
-- HPathTest
namespace EvenH
open Interval Layers
open EvenBase (triple)
noncomputable section
variable {a c r d x y b i j l k t v z n : Nat} {P Q : Board}
variable {m s q : Nat}

theorem caseW (g : FieldG a c r d m s) (f : Held a c d m s P) (l : 1≤t) (h : t≤m+1) :
    goodAt a c (triple a) P (a+(s+t)) ↔ pathTest a m (trim a d m s P) t := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  rw [testWindow g (f.bottom g) (by omega) (by omega) (.inr (by omega)),
    show min (s+t) s=s by omega,pathTest]
  by_cases e : t<m
  · rw [show max (s+t-m) s=s+0 by omega,wPop g,prevW g f l e,xPop g (by omega)]
    have k : m-t-1+t+1=m := by omega
    omega
  have z : ds a P (s+t-m) s=0 := pop0 (by intro; omega)
  rw [z,Nat.add_zero]
  by_cases q : t=m
  · subst t
    rw [show max (s+m-m) s=s+0 by omega,wPop g,xPop g (by omega)]; omega
  have k : t=m+1 := by omega
  subst t
  have v : cs a P s (s+(m+1))=Xn (trim a d m s P) m+1 := by
    unfold cs
    rw [←Nat.add_assoc,pop,ite_eq_left (by omega),bit1 (f.mid g _ (by omega) (by omega)),
        ←xPop g (by omega)]
    rfl
  rw [show max (s+(m+1)-m) s=s+1 by omega,wPop g,v]; omega

theorem clueTest (g : FieldG a c r d m s) (f : Held a c d m s P) :
    (triple a P ∨ ∃ x, x<2*a+s ∧ goodAt a c (triple a) P x) ↔
      clue a m (trim a d m s P) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have k := f.bottom g
  constructor
  · rintro (v|⟨x,h,w⟩)
    · exact False.elim (v.1 (_root_.EvenH.Ready.ends g.toFrame k.front (by omega) (by omega)))
    by_cases u : x<a
    · exact False.elim (f.quiet g ⟨_,u,w⟩)
    by_cases l : 2*a≤x
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le l
      exact False.elim ((k.protect g (j:=j) (by omega)).blocks w.2)
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt u)
    have y := (listB g k (by omega)).mp w
    have := y.2.1
    have lo : s<i := Nat.lt_of_not_ge (fun t=>f.lowFails g t w)
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt lo)
    exact ⟨t,(caseW g f (by omega) (by omega)).mp w⟩
  rintro ⟨t,v⟩
  have u : 1≤t ∧ t≤m+1 := by unfold pathTest at v; omega
  exact .inr ⟨_,by show a+(s+t)<2*a+s; omega,(caseW g f u.1 u.2).mpr v⟩

theorem gateC (g : FieldG a c r d m s) :
    Local a c (triple a) (deck a d) (2*a+s) (line a d m) (clue a m) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  refine ⟨fun _ f=>clueTest g f,?_⟩
  intro Q f j h _
  change Held a c d m s Q at f
  unfold line at h
  by_cases k : j<2*m
  · have t := f.midHit g (j:=s+j) (by omega) (by omega)
    rw [show 2*a+(s+j)=2*a+s+j by omega] at t
    obtain ⟨x,u,w⟩ := t; exact .inr ⟨x,by omega,w⟩
  obtain ⟨i,l,v⟩ := f.lowHit g (j:=s+j-a) (by omega) (by omega)
  rw [show 3*a+(s+j-a)=2*a+s+j by omega] at v
  exact .inr ⟨_,by show a+i<2*a+s; omega,v⟩

#print axioms gateC

end
end EvenH

-- HFlags
namespace EvenH
open Interval Layers
open EvenBase (triple)
noncomputable section
variable {a c r d x y b i j l k t v z n : Nat} {P Q : Board}
variable {m s q : Nat}

/-- Two counters for a game in which some attacks on the lower counter
    are forbidden, and others may delete upper points freely. -/
structure Counters (a c : Nat) (guard keep : Mark) (L U : Board → Nat) : Prop where
  live : ∀ P, keep P → ¬guard P
  move : ∀ P, keep P → ∀ x, goodAt a c guard P x →
    keep (cut a c P x) ∧ (L (cut a c P x)%2≠L P%2 ∨ U (cut a c P x)%2≠U P%2)
  reply : ∀ P, keep P → L P%2=1 ∨ U P%2=1 →
    ∃ x, P x ∧ keep (cut a c P x) ∧ L (cut a c P x)%2=0 ∧ U (cut a c P x)%2=0

theorem Counters.loss {guard keep : Mark} {L U : Board → Nat}
    (v : Counters a c guard keep L U) (f : keep P) (h : bounded P) :
    Loss a c guard P ↔ L P%2=0 ∧ U P%2=0 := by
  obtain ⟨k,sz⟩ := h
  induction e : count P k using Nat.strongRecOn generalizing P with
  | ind n ih =>
    have step (x) (p : P x) (g : keep (cut a c P x)) : Loss a c guard (cut a c P x) ↔
        L (cut a c P x)%2=0 ∧ U (cut a c P x)%2=0 :=
      ih _ (e ▸ dropSize a c p k (sz x p)) g (fun y z=>sz _ z.1) rfl
    rw [recursion,and_iff_right (v.live P f)]
    constructor
    · intro w
      apply Classical.byContradiction; intro j
      obtain ⟨x,p,g,l,u⟩ := v.reply P f (by omega)
      exact w ⟨x,p,(step x p g).mpr ⟨l,u⟩⟩
    rintro w ⟨x,p,z⟩
    have t := v.move P f x ⟨p,z⟩
    have := (step x p t.1).mp z; have := t.2; omega

structure Crown (a c d m : Nat) (P : Board) : Prop where
  row : Front a c (line a d m) 0 P
  full : ∀ i, i<m → P i
  pin : P (a-1)
  band : ∀ j, 1≤j → j≤m → P (a+j)

def ring (d m : Nat) (x : Nat) := 2*m≤x ∧ x<d+2
def Rn (d m : Nat) (P : Board) := pop P (2*m) (d+2)
def tips (a m : Nat) (P : Board) := pop P (2*a-m) (2*a+m)
def spanT (a m i : Nat) (P : Board) := pop P (2*a-m+i) (2*a+i)

theorem bitPop (P : Board) (i) : pop P i (i+1)=bit P i := by
  rw [pop,pop0 (by intro; omega),ite_eq_left (Nat.le_refl _),Nat.zero_add]

theorem crownX (f : Crown a c d m P) (h : t≤m) : Xn P t=t := by
  unfold Xn; rw [popfull (fun j _ l=>f.full j (by omega)),Nat.sub_zero]

theorem crownW (f : Crown a c d m P) :
    Wn a P 1 (m+1)=m := by
  unfold Wn; rw [popfull (by
    intro y l h
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show a≤y by omega)
    exact f.band j (by omega) (by omega))]; omega

theorem Crown.quiet (g : FieldG a c r d m s) (f : Crown a c d m P) : ¬clue a m P := by
  have := g.par; have := g.step
  have w : J a P=1 := bit1 f.pin
  rintro ⟨t,⟨l,u,_,v⟩|⟨_,_,v⟩|⟨_,b,_⟩⟩
  · rw [crownX f (by omega)] at v; omega
  · rw [crownX f (by omega)] at v; omega
  rw [crownW f] at b; omega

end
end EvenH

-- HGridX
namespace EvenH
open Interval Layers
open EvenBase (triple)
noncomputable section
variable {a c r d x y b i j l k t v z n : Nat} {P Q : Board}
variable {m s q : Nat}

/-- z=0 retains W₀, z=1 omits it. -/
def wind (a m i z : Nat) (P : Board) :=
  ∀ j, j≤m → (P (a+j) ↔ z≤j ∧ j<i)

theorem windCut (g : FieldG a c r d m s) (f : Crown a c d m P) (h : i<m)
    (z0 : z≤1) (v : P a ↔ z=0) :
    wind a m i z (cut a c P i) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  intro j l
  have w : P (a+j) ↔ z≤j := by
    by_cases u : j=0
    · subst j; rw [Nat.add_zero,v]; omega
    exact iff_of_true (f.band _ (by omega) l) (by omega)
  rw [cut,w]; unfold D; omega

theorem wind.shrink (g : FieldG a c r d m s) (v : wind a m i z P) (h : j<m) :
    wind a m (min i j) z (cut a c P j) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  intro y l; rw [cut,v _ l]; unfold D; omega

theorem wind.same (_g : FieldG a c r d m s) (v : wind a m i z P)
    (h : m<x) (n : x<a ∨ a+m<x) :
    wind a m i z (cut a c P x) := by
  intro j l; rw [cut,v _ l,and_iff_left (by unfold D; omega)]

theorem wind.sum (v : wind a m i z P) (h : t≤m+1) :
    Wn a P 0 t=min i t-z := by
  unfold Wn; rw [offsetPop,Gap.intervalPop (fun _=>True) _ (b:=z) (d:=min i t)
    (by omega) (by omega) ?_,popfull (by intros; trivial)]
  intro y _ u; rw [v y (by omega),true_and]; omega

theorem wind.tail (v : wind a m i z P) (z0 : z≤1) (h : i<m) :
    Wn a P 1 (m+1)=i-1 := by
  unfold Wn; rw [offsetPop,Gap.intervalPop (fun _=>True) _ (b:=1) (d:=i)
    (by omega) (by omega) ?_,popfull (by intros; trivial)]
  intro y l u; rw [v y (by omega),true_and]; omega

theorem cutX (g : FieldG a c r d m s) (h : i<t) (u : t≤m) (p : P i) :
    Xn (cut a c P i) t+1=Xn P t := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  exact popDrop (Nat.zero_le _) h p (fun _ _ l=>hkeep (by omega) (by omega))

theorem keepX (v : t≤x) : Xn (cut a c P x) t=Xn P t :=
  popEq (fun _ _ h=>before (by omega))

theorem dropW (g : FieldG a c r d m s) (v : a+l≤x) (u : x<a+t) (h : t≤m+1)
    (p : P x) : Wn a (cut a c P x) l t+1=Wn a P l t := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  apply popDrop v u p; intro y k w; exact and_congr_right fun _=>by unfold D; omega

theorem nextW (g : FieldG a c r d m s) (l : t≤m)
    (v : x=a-1) : Wn a (cut a c P x) 0 t=Wn a P 0 t := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  apply popEq; intro y k w; exact and_iff_left (by unfold D; omega)

end
end EvenH

-- HTraps
namespace EvenH
open Interval Layers
open EvenBase (triple)
noncomputable section
variable {a c r d x y b i j l k t v z n : Nat} {P Q : Board}
variable {m s q : Nat}

theorem cutJ (a c : Nat) (P : Board) : J a (cut a c P (a-1))=0 :=
  bit0 (fun t=>t.2 (.inl rfl))

theorem trap (_g : FieldG a c r d m s) (w : Wn a P 0 m%2=0)
    (v : Wn a P 1 (m+1)%2=0) : clue a m P := by
  by_cases e : Xn P m%2=0
  · exact ⟨m,.inr (.inl ⟨rfl,w,e⟩)⟩
  exact ⟨m+1,.inr (.inr ⟨rfl,v,by omega⟩)⟩

theorem Crown.cutJ (g : FieldG a c r d m s) (f : Crown a c d m P) :
    clue a m (cut a c P (a-1)) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  by_cases u : P a
  · refine ⟨2,.inl ⟨by omega,by omega,?_,?_⟩⟩
    · rw [nextW g (by omega) rfl]
      have v (x) (l : a+0≤x) (h : x<a+2) : P x := by
        by_cases z : x=a
        · exact z.symm ▸ u
        rw [show x=a+1 by omega]; exact f.band _ (by omega) (by omega)
      unfold Wn; rw [popfull v]; omega
    rw [keepX (by omega),crownX f (by omega),EvenH.cutJ]
  refine ⟨1,.inl ⟨by omega,by omega,?_,?_⟩⟩
  · rw [nextW g (by omega) rfl]
    unfold Wn; rw [Nat.add_zero,bitPop,bit0 u]
  rw [keepX (by omega),crownX f (by omega),EvenH.cutJ]

theorem Crown.cutW (g : FieldG a c r d m s) (f : Crown a c d m P)
    (l : a+1≤x) (h : x<a+(m+1)) (p : P x) : clue a m (cut a c P x) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  refine ⟨m+1,.inr (.inr ⟨rfl,?_,?_⟩)⟩
  · have v := dropW g l h (by omega) p
    rw [crownW f] at v; omega
  rw [keepX (by omega),crownX f (by omega)]; omega

theorem Crown.forbidden (g : FieldG a c r d m s) (f : Crown a c d m P)
    (w : goodAt a c (clue a m) P x) (l : a-1≤x) (h : x<a+(m+1)) : x=a := by
  by_cases k : x=a-1
  · subst x; exact False.elim ((recursion.mp w.2).1 (f.cutJ g))
  by_cases t : x=a
  · exact t
  exact False.elim ((recursion.mp w.2).1 (f.cutW g (by omega) h w.1))

theorem invalidX (g : FieldG a c r d m s) (f : Crown a c d m P)
    (h : i<m) (z0 : z≤1) (v : P a ↔ z=0) (e : (i-z)%2=0) :
    clue a m (cut a c P i) := by
  have w := windCut g f h z0 v
  refine ⟨m,.inr (.inl ⟨rfl,?_,?_⟩)⟩
  · rw [w.sum (by omega),show min i m=i by omega]; exact e
  have := g.step; have := g.par
  have s0 := cutX g h (Nat.le_refl _) (f.full _ h)
  rw [crownX f (by omega)] at s0; omega

end
end EvenH

-- HCanopy
namespace EvenH
open Interval Layers
open EvenBase (triple)
noncomputable section
variable {a c r d x y b i j l k t v z n : Nat} {P Q : Board}
variable {m s q : Nat}

def tipZone (a m i : Nat) (x : Nat) := 2*a-m+i≤x ∧ x<2*a+i
abbrev ZRow (a c d m) := Front a c (line a d m) 0

structure Dome (a c d m i z : Nat) (P : Board) : Prop where
  row : ZRow a c d m P
  valid : i<m
  first : ∀ j, j<i → P j
  none : ¬P i
  slots : wind a m i z P
  roof : ∀ x, P x → x<a+i ∨ tipZone a m i x

theorem dome (g : FieldG a c r d m s) (f : Crown a c d m P) (h : i<m)
    (z0 : z≤1) (v : P a ↔ z=0) : Dome a c d m i z (cut a c P i) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  refine ⟨f.row.cutAt (Nat.zero_le _),h,fun j l=>(before l).mpr (f.full _ (by omega)),
    fun t=>t.2 (.inl rfl),windCut g f h z0 v,?_⟩
  intro y t; have := t.2; unfold D at this; unfold tipZone; omega

theorem Dome.stay (g : FieldG a c r d m s) (f : Dome a c d m i z P)
    (h : m<x) (n : x<a ∨ a+m<x) : Dome a c d m i z (cut a c P x) :=
  ⟨f.row.cutAt (Nat.zero_le _),f.valid,
   fun j l=>(before (by have := f.valid; omega)).mpr (f.first _ l),
   fun t=>f.none t.1,f.slots.same g h n,fun y t=>f.roof _ t.1⟩

theorem Dome.smaller (g : FieldG a c r d m s) (f : Dome a c d m i z P) (h : j<m) :
    Dome a c d m (min i j) z (cut a c P j) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  refine ⟨f.row.cutAt (Nat.zero_le _),by omega,
    fun y l=>(before (by omega)).mpr (f.first y (by omega)),?_,f.slots.shrink g h,?_⟩
  · intro p
    by_cases e : i≤j
    · rw [show min i j=i by omega] at p; exact f.none p.1
    rw [show min i j=j by omega] at p; exact p.2 (.inl rfl)
  intro x p
  have := f.roof x p.1; have := f.valid; have := p.2
  unfold tipZone D at *; omega

theorem Dome.size (_g : FieldG a c r d m s) (f : Dome a c d m i z P)
    (x) (h : P x) : x<2*a+m := by
  have := f.valid; have := f.roof x h
  unfold tipZone at *; omega

theorem Dome.places (f : Dome a c d m i z P) (p : P x) :
    x<m ∨ ring d m x ∨ x=a-1 ∨ a≤x ∧ x<a+i ∨ tipZone a m i x := by
  have := f.row.1 x p; have := f.roof x p
  unfold line ring tipZone at *; omega

theorem rowsForce (g : FieldG a c r d m s) (h : i<m) (u : ring d m y) (v : tipZone a m i x) :
    D a c y x := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  unfold ring at u; unfold tipZone at v; unfold D; omega

theorem Dome.forceR (g : FieldG a c r d m s) (f : Dome a c d m i z P)
    (p : P x) (l : 2*a-m≤x) (h : ring d m y) : P y := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have := f.valid
  exact f.row.2.2 _ p _ (.inr (.inl h)) (rowsForce g f.valid h
    ((f.roof x p).resolve_left (by omega)))

end
end EvenH

end Twenty
