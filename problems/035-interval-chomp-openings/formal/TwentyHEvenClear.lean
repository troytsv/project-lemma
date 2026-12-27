import TwentyHCanopy
namespace Twenty
open _root_.EvenH
-- HTips
namespace EvenH
open Interval Layers
open EvenBase (triple)
noncomputable section
variable {a c r d x y b i j l k t v z n : Nat} {P Q : Board}
variable {m s q : Nat}

theorem tipCount (g : FieldG a c r d m s) (h : i<m) :
    tips a m (cut a c P i)=spanT a m i P := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  apply Gap.intervalPop P _ (by omega) (by omega)
  intro y l u; exact and_congr_right fun _=>by unfold D; omega

theorem tipDrop (g : FieldG a c r d m s) (q : P x) (l : 2*a-m≤x) (h : x<2*a+m) :
    tips a m (cut a c P x)+1=tips a m P := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  apply popDrop l h q
  intro y t u; exact and_congr_right fun _=>by unfold D; omega

theorem Rdrop (g : FieldG a c r d m s) (p : P x) (h : ring d m x) :
    Rn d m (cut a c P x)+1=Rn d m P := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  apply popDrop h.1 h.2 p
  intro y t u; exact and_congr_right fun _=>by unfold D; omega

theorem Rkeep (g : FieldG a c r d m s) (w : x<m ∨ d+2≤x) :
    Rn d m (cut a c P x)=Rn d m P := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  apply popEq; intro y t u; exact and_iff_left (by unfold D; omega)

theorem Dome.noTip (g : FieldG a c r d m s) (f : Dome a c d m i z P)
    (h : ring d m x) : tips a m (cut a c P x)=0 := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have := f.valid
  refine pop0 ?_
  intro y l _ u
  exact u.2 (rowsForce g f.valid h ((f.roof y u.1).resolve_left (by omega)))

theorem Dome.fullR (g : FieldG a c r d m s) (f : Dome a c d m i z P)
    (w : tips a m P ≠ 0) : ∀ j, ring d m j → P j := by
  obtain ⟨x,l,_,p⟩ := popPoint w
  exact fun _ v => f.forceR g p l v

theorem tipLess (w : tips a m P = 0) : tips a m (cut a c P x)=0 := by
  apply pop0
  intro y l h p; exact Nat.ne_of_gt (contains l h p.1) w

theorem ringTake (g : FieldG a c r d m s) (f : Dome a c d m i z P)
    (t : Rn d m P≠0 ∨ tips a m P≠0) : ∃ x, ring d m x ∧ P x := by
  rcases t with q|q
  · obtain ⟨x,l,h,p⟩ := popPoint q; exact ⟨x,⟨l,h⟩,p⟩
  have := g.room
  have v : ring d m (2*m) := ⟨by omega,by omega⟩
  exact ⟨2*m,v,f.fullR g q _ v⟩

theorem Rstep (g : FieldG a c r d m s) (h : i<m) :
    Rn d m (cut a c P i)=Rn d m P := Rkeep g (.inl h)

theorem crownRight (g : FieldG a c r d m s) (f : Crown a c d m P)
    (l : d+2≤x) (h : a+m<x) : Crown a c d m (cut a c P x) := by
  have := g.room
  exact ⟨f.row.cutAt (Nat.zero_le _),fun j u=>(before (by omega)).mpr (f.full _ u),
    (before (by omega)).mpr f.pin,fun j v w=>(before (by omega)).mpr (f.band j v w)⟩

end
end EvenH

-- HOddPath
namespace EvenH
open Interval Layers
open EvenBase (triple)
noncomputable section
variable {a c r d x y b i j l k t v z n : Nat} {P Q : Board}
variable {m s q : Nat}

structure OddPath (a c d m i : Nat) (P : Board) extends Dome a c d m i 0 P where
  odd : i%2=1
  pin : 1<i → P (a-1)
  single : ∀ j, j<m → (P j ↔ j≠i)

theorem OddPath.count (u : OddPath a c d m i P) : Xn P m=m-1 := by
  have := popDrop (Q:=P) (P:=fun _=>True) (Nat.zero_le _) u.valid True.intro
    (by intro y _ l; rw [u.single _ l,true_and])
  rw [popfull (P:=fun _=>True) (by intros; trivial)] at this; unfold Xn; omega

theorem OddPath.quiet (g : FieldG a c r d m s) (u : OddPath a c d m i P) : ¬clue a m P := by
  have := g.par; have := g.step; have := u.odd; have := u.valid
  rintro ⟨t,⟨l,h,w,p⟩|⟨_,w,_⟩|⟨_,_,v⟩⟩
  · rw [u.slots.sum (by omega)] at w
    have v : J a P=1 := bit1 (u.pin (by omega))
    unfold Xn at p; rw [popfull (fun j _ k=>u.first j (by omega))] at p; omega
  · rw [u.slots.sum (by omega)] at w; omega
  rw [u.count] at v; omega

theorem OddPath.xTrap (g : FieldG a c r d m s) (u : OddPath a c d m i P) (h : j<m)
    (p : P j) : clue a m (cut a c P j) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have := u.odd; have := u.valid
  have n := (u.single j h).mp p
  have v := u.slots.shrink g h
  by_cases k : j<i ∧ 0<j ∧ j%2=0
  · refine ⟨j+1,.inl ⟨by omega,by omega,?_,?_⟩⟩
    · rw [v.sum (by omega)]; omega
    have e : J a (cut a c P j)=1 := bit1 ⟨u.pin (by omega),by unfold D; omega⟩
    have z := cutX g (t:=j+1) (by omega) (by omega) p
    have w : Xn P (j+1)=j+1 := by
      unfold Xn; rw [popfull (fun y _ l=>u.first _ (by omega)),Nat.sub_zero]
    omega
  refine ⟨m+1,.inr (.inr ⟨rfl,?_,?_⟩)⟩
  · rw [v.tail (by omega) (by omega)]; omega
  have := u.count; have := cutX g h (Nat.le_refl _) p; omega

theorem OddPath.wTrap (g : FieldG a c r d m s) (u : OddPath a c d m i P)
    (l : a≤x) (h : x<a+i) (p : P x) : clue a m (cut a c P x) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have := u.odd; have := u.valid
  refine ⟨m,.inr (.inl ⟨rfl,?_,?_⟩)⟩
  · have w := dropW g (l:=0) (t:=m) l (by omega) (by omega) p
    rw [u.slots.sum (by omega)] at w; omega
  rw [keepX (by omega),u.count]; omega

theorem OddPath.pinTrap (g : FieldG a c r d m s) (u : OddPath a c d m i P)
    (l : 1<i) : clue a m (cut a c P (a-1)) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  refine ⟨2,.inl ⟨by omega,by omega,?_,?_⟩⟩
  · rw [nextW g (by omega) rfl,u.slots.sum (by omega)]; omega
  rw [keepX (by omega),cutJ]
  unfold Xn; rw [popfull (fun j _ p=>u.first j (by omega))]

end
end EvenH

-- HOddClear
namespace EvenH
open Interval Layers
open EvenBase (triple)
noncomputable section
variable {a c r d x y b i j l k t v z n : Nat} {P Q : Board}
variable {m s q : Nat}

def lowZone (a d m i x : Nat) := ring d m x ∨ i=1 ∧ x=a-1

theorem oddClear (g : FieldG a c r d m s) (h : i<m) :
    Clearing a c (clue a m) (OddPath a c d m i)
      (lowZone a d m i) (tipZone a m i) (2*a+i) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  refine ⟨?_,?_,?_,fun _ f=>f.quiet g,?_,?_,?_⟩
  · intro x v; unfold lowZone ring tipZone at v; omega
  · intro x y v w; unfold lowZone ring tipZone at v; unfold D at w; omega
  · intro x y v w; unfold tipZone at v; unfold lowZone ring at w; unfold D; omega
  · intro Q f x w
    have n := (recursion.mp w.2).1
    rcases f.toDome.places w.1 with v|v|v|⟨l,u⟩|v
    · exact False.elim (n (f.xTrap g v w.1))
    · exact .inl (.inl v)
    · by_cases k : i=1
      · exact .inl (.inr ⟨k,v⟩)
      subst x; have := f.odd; exact False.elim (n (f.pinTrap g (by omega)))
    · exact False.elim (n (f.wTrap g l u w.1))
    exact .inr v
  · intro Q f x v _
    unfold lowZone ring tipZone at v
    refine ⟨f.toDome.stay g (by omega) (by omega),f.odd,?_,?_⟩
    · intro j; exact ⟨f.pin j,by unfold D; omega⟩
    intro j l; rw [before (by omega),f.single j l]
  intro Q f y l p
  have v : ring d m (2*m) := ⟨by omega,by omega⟩
  exact ⟨2*m,.inl v,f.toDome.forceR g p (by have := l.1; omega) v,
    fun _ t=>rowsForce g h v t⟩

theorem lowTally (g : FieldG a c r d m s) :
    tally (2*a+i) (lowZone a d m i) P=Rn d m P+(if i=1 then J a P else 0) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  unfold Interval.tally
  rw [Gap.add _ (j:=a-1) (by omega) (by omega)]
  congr 1
  · apply Gap.intervalPop _ _ (by omega) (by omega)
    intro y l u
    rw [and_comm]; apply and_congr_right; intro _
    unfold lowZone ring; omega
  split
  next z =>
    rw [show J a P=pop P (a-1) (a-1+1) from (bitPop _ _).symm]
    apply Gap.intervalPop _ _ (by omega) (by omega)
    intro y l u; rw [and_comm]; apply and_congr_right; intro _
    unfold lowZone ring; omega
  next z =>
    apply pop0; intro y l h p
    have := p.1; unfold lowZone ring at this; omega

theorem oddX (g : FieldG a c r d m s) (f : Crown a c d m P)
    (v : P a) (h : i<m) (o : i%2=1) :
    goodAt a c (clue a m) P i ↔
      (Rn d m P + if i=1 then 1 else 0)%2=0 ∧ spanT a m i P%2=0 := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have p : OddPath a c d m i (cut a c P i) :=
    ⟨dome g f h (z:=0) (by omega) (iff_of_true v rfl),o,
      fun _=> ⟨f.pin,by unfold D; omega⟩,fun j l=>by
        rw [hkeep (by omega) (by omega),and_iff_right (f.full _ l)]⟩
  have e : J a (cut a c P i)=1 := bit1 ⟨f.pin,by unfold D; omega⟩
  have b : tally (2*a+i) (tipZone a m i) (cut a c P i)=spanT a m i P := by
    apply Gap.intervalPop P _ (by omega) (by omega)
    intro y l u; unfold tipZone cut D
    refine ⟨fun q=>⟨q.2.1,q.1⟩,fun q=>⟨q.2,q.1,by omega⟩⟩
  rw [goodAt,and_iff_right (f.full _ h),(oddClear g h).loss p (cutBound ..),
    lowTally g,Rkeep g (.inl h),e,b]

#print axioms oddX

end
end EvenH

-- HEvenPath
namespace EvenH
open Interval Layers
open EvenBase (triple)
noncomputable section
variable {a c r d x y b i j l k t v z n : Nat} {P Q : Board}
variable {m s q : Nat}

structure EvenPath (a c d m i : Nat) (P : Board) extends Dome a c d m i 1 P where
  two : 2≤i
  even : i%2=0
  pin : P (a-1)

theorem EvenPath.quiet (u : EvenPath a c d m i P) : ¬clue a m P := by
  have := u.two; have := u.even; have := u.valid
  have j : J a P=1 := bit1 u.pin
  rintro ⟨t,⟨l,v,k,w⟩|⟨_,v,_⟩|⟨_,v,_⟩⟩
  · rw [u.slots.sum (by omega)] at k
    unfold Xn at w
    rw [popfull (fun y _ h=>u.first _ (by omega))] at w; omega
  · rw [u.slots.sum (by omega)] at v; omega
  rw [u.slots.tail (by omega) u.valid] at v; omega

theorem EvenPath.xTrap (g : FieldG a c r d m s) (f : EvenPath a c d m i P)
    (u : j<m) (h : ¬(2≤min i j ∧ min i j%2=0)) : clue a m (cut a c P j) := by
  have v := f.slots.shrink g u
  apply trap g
  · rw [v.sum (by omega)]; omega
  rw [v.tail (by omega) (by omega)]; omega

theorem EvenPath.wTrap (g : FieldG a c r d m s) (f : EvenPath a c d m i P)
    (l : a≤x) (h : x<a+i) (p : P x) : clue a m (cut a c P x) := by
  have := f.two; have := f.valid; have := f.even
  have ne : x≠a+0 := fun y=>by
    have := (f.slots 0 (by omega)).mp (show P (a+0) from y ▸ p); omega
  apply trap g
  · have w := dropW g (l:=0) (t:=m) l (by omega) (by omega) p
    rw [f.slots.sum (by omega)] at w; omega
  have w := dropW g (l:=1) (t:=m+1) (by omega) (by omega) (by omega) p
  rw [f.slots.tail (by omega) f.valid] at w; omega

theorem EvenPath.pinTrap (g : FieldG a c r d m s) (f : EvenPath a c d m i P) :
    clue a m (cut a c P (a-1)) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have := f.two
  refine ⟨1,.inl ⟨by omega,by omega,?_,?_⟩⟩
  · rw [nextW g (by omega) rfl,f.slots.sum (by omega)]; omega
  rw [keepX (by omega),cutJ]
  unfold Xn; rw [popfull (fun j _ p=>f.first j (by omega))]

theorem EvenPath.more (g : FieldG a c r d m s) (f : EvenPath a c d m i P)
    (u : j<m) (h : 2≤min i j ∧ min i j%2=0) :
    EvenPath a c d m (min i j) (cut a c P j) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  exact ⟨f.toDome.smaller g u,h.1,h.2,⟨f.pin,by unfold D; omega⟩⟩

theorem EvenPath.again (g : FieldG a c r d m s) (f : EvenPath a c d m i P)
    (h : ring d m x ∨ tipZone a m i x) :
    EvenPath a c d m i (cut a c P x) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  unfold ring tipZone at h
  exact ⟨f.toDome.stay g (by omega) (by omega),f.two,f.even,
    ⟨f.pin,by unfold D; omega⟩⟩

theorem EvenPath.choice (_g : FieldG a c r d m s) (f : EvenPath a c d m i P)
    (o : Xn P m%2=1) :
    ∃ j, P j ∧ j<m ∧ 2≤min i j ∧ min i j%2=0 := by
  have := f.two; have := f.valid; have := f.even
  by_cases h : 2<i
  · exact ⟨2,f.first _ h,by omega,by omega,by omega⟩
  have e : pop P 0 2=2 := by rw [popfull (fun j _ k=>f.first j (by omega))]
  unfold Xn at o; rw [Gap.add P (j:=2) (by omega) (by omega)] at o
  obtain ⟨j,v,u,p⟩ := popPoint (show pop P 2 m≠0 by omega)
  exact ⟨j,p,u,by omega,by omega⟩

end
end EvenH

-- HEvenClear
namespace EvenH
open Interval Layers
open EvenBase (triple)
noncomputable section
variable {a c r d x y b i j l k t v z n : Nat} {P Q : Board}
variable {m s q : Nat}

def tMass (d m : Nat) (P : Board) := Xn P m + Rn d m P

theorem evenClear (g : FieldG a c r d m s) :
    Counters a c (clue a m) (fun Q=>∃ i, EvenPath a c d m i Q) (tMass d m) (tips a m) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  refine ⟨?_,?_,?_⟩
  · rintro Q ⟨_,t⟩; exact t.quiet
  · rintro Q ⟨i,f⟩ x v
    have n := (recursion.mp v.2).1
    rcases f.toDome.places v.1 with h|h|h|⟨l,h⟩|h
    · have c0 := cutX g h (Nat.le_refl _) v.1
      refine ⟨⟨_,f.more g h (Classical.byContradiction (fun p=>n (f.xTrap g h p)))⟩,.inl ?_⟩
      unfold tMass; rw [Rkeep g (.inl h)]; omega
    · refine ⟨⟨_,f.again g (.inl h)⟩,.inl ?_⟩
      have := Rdrop g v.1 h
      unfold tMass; rw [keepX (by have := h.1; omega)]; omega
    · subst x; exact False.elim (n (f.pinTrap g))
    · exact False.elim (n (f.wTrap g l h v.1))
    refine ⟨⟨_,f.again g (.inr h)⟩,.inr ?_⟩
    have := tipDrop g v.1 (by have := h.1; omega) (f.toDome.size g _ v.1); omega
  rintro Q ⟨i,f⟩ w
  by_cases o : tMass d m Q%2=1
  · by_cases q : Rn d m Q≠0 ∨ tips a m Q≠0
    · obtain ⟨x,u,p⟩ := ringTake g f.toDome q
      refine ⟨x,p,⟨i,f.again g (.inl u)⟩,?_,by rw [f.toDome.noTip g u]⟩
      have := Rdrop g p u
      unfold tMass at *; rw [keepX (by have := u.1; omega)]; omega
    obtain ⟨x,p,h,k⟩ := f.choice g (by unfold tMass at o; omega)
    have := cutX g h (Nat.le_refl _) p
    refine ⟨x,p,⟨_,f.more g h k⟩,?_,by rw [tipLess (by omega)]⟩
    unfold tMass at *; rw [Rkeep g (.inl h)]; omega
  obtain ⟨x,l,u,p⟩ := popPoint (show tips a m Q≠0 by omega)
  have v := f.valid
  have e := (f.roof _ p).resolve_left (by omega)
  refine ⟨x,p,⟨_,f.again g (.inr e)⟩,?_,by have := tipDrop g p l u; omega⟩
  unfold tMass at *; rw [keepX (by omega),Rkeep g (.inr (by omega))]; omega

theorem evenX (g : FieldG a c r d m s) (f : Crown a c d m P)
    (v : ¬P a) (h : i<m) (l : 2≤i) (o : i%2=0) :
    goodAt a c (clue a m) P i ↔ Rn d m P%2=0 ∧ spanT a m i P%2=0 := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have q : EvenPath a c d m i (cut a c P i) :=
    ⟨dome g f h (z:=1) (by omega) (iff_of_false v (by decide)),l,o,
      ⟨f.pin,by unfold D; omega⟩⟩
  have w := cutX g h (Nat.le_refl _) (f.full _ h)
  rw [crownX f (by omega)] at w
  rw [goodAt,and_iff_right (f.full _ h),(evenClear g).loss (P:=cut a c P i)
    ⟨_,q⟩ (cutBound ..),tMass,Rkeep g (.inl h),tipCount g h]
  omega

#print axioms evenClear
#print axioms evenX

end
end EvenH

end Twenty
