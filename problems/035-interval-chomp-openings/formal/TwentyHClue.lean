import TwentyHLocal
namespace Twenty
open _root_.EvenH
-- HMove
namespace EvenH
open Interval Layers
open EvenBase (triple)
noncomputable section
variable {a c r d x y b i j l k t v z n : Nat} {P Q : Board}
variable {m s q : Nat}

theorem fromFull (g : FieldG a c r d m s) (f : Front a c (Physical.Board a c)
    (4*a-c+(2*a+s)) P) (u : x<6*a-c) :
    goodAt a c off P x ↔
      (x=5*a-c-2 ∧ pop P (6*a-c+(r-2)) (6*a-c+(a-2))%2=0) ∨
      ∃ i, x=5*a-c+i ∧ d≤m+i ∧ i<r ∧ (i%2=1 ∨ s<i) ∧
        (pop P (6*a-c+min i s) (6*a-c+i) +
        pop P (7*a-c+(i-m)) (7*a-c+min i s))%2=0 ∧
        pop P (7*a-c+max (i-m) (min i s)) (7*a-c+i)%2=0 := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  let Q := slide (4*a-c) (deck a d) P
  have v := slideFront (deck a d) f (fun j _=>fullAfter g.toFrame.grid.region (by omega) j)
  have k : AllB a c d s Q := by
    exact ⟨⟨v.1,fun j l=>v.2.1 _ (by omega),v.2.2⟩,
      fun j h=>v.2.1 _ (by omega) (.inr (by omega)),
      fun j h=>v.2.1 _ (by omega) (.inr (by omega))⟩
  have cc (l t : Nat) : cs a Q l t=pop P (6*a-c+l) (6*a-c+t) := by
    rw [offsetPop]; apply popEq; intro j _ _
    unfold C Q slide; rw [and_iff_right (show deck a d (2*a+j) from .inr (by omega)),
      show 4*a-c+(2*a+j)=6*a-c+j by omega]
  have dd (l t : Nat) : ds a Q l t=pop P (7*a-c+l) (7*a-c+t) := by
    rw [offsetPop]; apply popEq; intro j _ _
    unfold E3 Q slide; rw [and_iff_right (show deck a d (3*a+j) from .inr (by omega)),
      show 4*a-c+(3*a+j)=7*a-c+j by omega]
  have rule (i) (h : i<a) : goodAt a c (triple a) Q (a+i) ↔
      d≤m+i ∧ i<r ∧ (i%2=1 ∨ s<i) ∧
        (pop P (6*a-c+min i s) (6*a-c+i) +
        pop P (7*a-c+(i-m)) (7*a-c+min i s))%2=0 ∧
        pop P (7*a-c+max (i-m) (min i s)) (7*a-c+i)%2=0 := by
    rw [listB g k h,windowRule,cc,dd,dd]
  rw [moveFirst g.toFrame f (by omega)]
  constructor
  · rintro ⟨j,e,w⟩
    by_cases l : j<a
    · have t := (ruleA g k l).mp w
      rw [cc] at t; exact .inl ⟨by omega,t.2⟩
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt l)
    exact .inr ⟨i,by omega,(rule i (by omega)).mp w⟩
  rintro (⟨e,t⟩|⟨i,h,p⟩)
  · exact ⟨a-2,by omega,(ruleA g k (by omega)).mpr ⟨rfl,by rw [cc]; exact t⟩⟩
  exact ⟨a+i,by omega,(rule i (by omega)).mpr p⟩

end
end EvenH

-- HStrip
namespace EvenH
open Interval Layers
open EvenBase (triple)
noncomputable section
variable {a c r d x y b i j l k t v z n : Nat} {P Q : Board}

variable {m s q : Nat}

/-- The position after ignoring the lower rows. The middle interval consists
    of the two last C's and the free initial segment of D. -/
def line (a d m : Nat) : Board :=
  fun i => i<m ∨ 2*m≤i ∧ i<d+2 ∨ a-1≤i

abbrev Held (a c d m s : Nat) :=
  Frozen a c (deck a d) (2*a+s) (line a d m)

def heldX (a r : Nat) (P : Board) := ∀ j, r-2≤j → j<a-2 → C a P j
def heldW (a d m s : Nat) (P : Board) := ∀ j, d-2*m≤j → j<s-1 → E3 a P j

theorem Held.bottom (_g : FieldG a c r d m s) (f : Held a c d m s P) :
    AllB a c d s P :=
  ⟨⟨f.1.1,fun _ l=>f.1.2.1 _ (by omega),f.1.2.2⟩,
    fun _ h=>f.1.2.1 _ (by omega) (.inr (by omega)),
    fun _ h=>f.1.2.1 _ (by omega) (.inr (by omega))⟩

theorem Held.mid (g : FieldG a c r d m s) (f : Held a c d m s P) : heldX a r P := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  intro j l h
  refine f.2 _ (.inr (by omega)) ?_
  rintro ⟨i,t,e⟩; unfold line at t; omega

theorem Held.earlyW (g : FieldG a c r d m s) (f : Held a c d m s P) :
    heldW a d m s P := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  intro j l h
  refine f.2 _ (.inr (by omega)) ?_
  rintro ⟨i,t,e⟩; unfold line at t; omega

theorem Held.quiet (g : FieldG a c r d m s) (f : Held a c d m s P) : ¬Hwin a c P := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  rw [(Held.bottom g f).zero g]
  unfold cs; rw [popfull (f.mid g)]; omega

theorem Held.midHit (g : FieldG a c r d m s) (f : Held a c d m s P)
    (l : r-2≤j) (h : j<a-2) :
    Hwin a c (cut a c P (2*a+j)) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have w := f.bottom g
  have t : AllB a c d s (cut a c P (2*a+j)) :=
    ⟨w.front.cutAt (by omega),fun i h=>(skipC (by omega) h).mpr (w.full i h),
      fun i u=>(before (by omega)).mpr (w.strip i u)⟩
  rw [t.zero g]
  have e : cs a (cut a c P (2*a+j)) (r-2) (a-2)+1=cs a P (r-2) (a-2) := by
    apply popDrop l h (f.mid g _ l h)
    intro z _ v; exact and_congr_right fun _=>by unfold D; omega
  unfold cs at *; rw [popfull (P:=C a P) (f.mid g)] at e; omega

end
end EvenH

-- HStripW
namespace EvenH
open Interval Layers
open EvenBase (triple)
noncomputable section
variable {a c r d x y b i j l k t v z n : Nat} {P Q : Board}
variable {m s q : Nat}

theorem lowBTest (g : FieldG a c r d m s) (k : AllB a c d s P)
    (l : d≤m+i) (h : i<s) (o : i%2=1) :
    goodAt a c (triple a) P (a+i) ↔ ds a P (i-m) i%2=0 := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  rw [testWindow g k l (by omega) (.inl o),show min i s=i by omega,
    show max (i-m) i=i by omega,show cs a P i i=0 from pop0 (by intro; omega),
    Nat.zero_add,show ds a P i i=0 from pop0 (by intro; omega),and_iff_left (by decide)]

theorem Held.lowFails (g : FieldG a c r d m s) (f : Held a c d m s P)
    (h : i≤s) : ¬goodAt a c (triple a) P (a+i) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  intro w
  have v := (listB g (f.bottom g) (by omega)).mp w
  have := v.1; have := v.2.2.1
  have e := (lowBTest g (f.bottom g) (by omega) (by omega) (by omega)).mp w
  unfold ds at e; rw [popfull (fun j l h=>f.earlyW g j (by omega) (by omega))] at e; omega

theorem Held.lowHit (g : FieldG a c r d m s) (f : Held a c d m s P)
    (l : d-2*m≤j) (h : j<s-1) :
    ∃ i, i<a ∧ goodAt a c (triple a) (cut a c P (3*a+j)) (a+i) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  let i := max (d-m) (j+1+j%2)
  have b : d≤m+i ∧ i<s ∧ i%2=1 ∧ i-m≤j ∧ j<i := by unfold i; omega
  have w := f.bottom g
  have t : AllB a c d s (cut a c P (3*a+j)) :=
    ⟨w.front.cutAt (by omega),fun y h=>(skipC (by omega) h).mpr (w.full y h),
      fun y u=>(before (by omega)).mpr (w.strip y u)⟩
  refine ⟨i,by omega,(lowBTest g t (by omega) (by omega) (by omega)).mpr ?_⟩
  have e : ds a (cut a c P (3*a+j)) (i-m) i+1=ds a P (i-m) i := by
    apply popDrop (by omega) (by omega) (f.earlyW g j l h)
    intro z _ v; exact and_congr_right fun _=>by unfold D; omega
  unfold ds at *
  rw [popfull (P:=E3 a P) (fun z u t=>f.earlyW g z (by omega) (by omega))] at e; omega

end
end EvenH

-- HClue
namespace EvenH
open Interval Layers
open EvenBase (triple)
noncomputable section
variable {a c r d x y b i j l k t v z n : Nat} {P Q : Board}
variable {m s q : Nat}

def Xn (P : Board) (t : Nat) := pop P 0 t
def Wn (a : Nat) (P : Board) (l t : Nat) := pop P (a+l) (a+t)
def J (a : Nat) (P : Board) := bit P (a-1)

def pathTest (a m : Nat) (P : Board) (t : Nat) :=
  (1≤t ∧ t<m ∧ Wn a P 0 t%2=0 ∧ Xn P t%2=(t+J a P)%2) ∨
  (t=m ∧ Wn a P 0 m%2=0 ∧ Xn P m%2=0) ∨
  (t=m+1 ∧ Wn a P 1 (m+1)%2=0 ∧ Xn P m%2=1)
def clue (a m : Nat) (P : Board) := ∃ t, pathTest a m P t

abbrev trim (a d m s : Nat) (P : Board) := slide (2*a+s) (line a d m) P

theorem xPop (_g : FieldG a c r d m s) (h : t≤m) :
    cs a P s (s+t)=Xn (trim a d m s P) t := by
  unfold cs C Xn
  rw [←offsetPop,show 2*a+(s+t)=2*a+s+t by omega,
    show pop P (2*a+s) (2*a+s+t) = pop P (2*a+s+0) (2*a+s+t) by rfl,
    offsetPop]
  apply popEq
  intro y _ u; exact (and_iff_right (show line a d m y from .inl (by omega))).symm

theorem wPop (_g : FieldG a c r d m s) (l t : Nat) :
    ds a P (s+l) (s+t)=Wn a (trim a d m s P) l t := by
  unfold ds E3 Wn
  rw [←offsetPop,show 3*a+(s+l)=2*a+s+(a+l) by omega,
    show 3*a+(s+t)=2*a+s+(a+t) by omega,offsetPop]
  apply popEq
  intro y v _
  exact (and_iff_right (show line a d m y from .inr (.inr (by omega)))).symm

theorem jPop (g : FieldG a c r d m s) :
    bit (E3 a P) (s-1)=J a (trim a d m s P) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have e : trim a d m s P (a-1) ↔ E3 a P (s-1) := by
    unfold trim slide E3
    rw [and_iff_right (show line a d m (a-1) from .inr (.inr (by omega))),
      show 2*a+s+(a-1)=3*a+(s-1) by omega]
  unfold J
  by_cases w : E3 a P (s-1)
  · rw [bit1 w,bit1 (e.mpr w)]
  rw [bit0 w,bit0 (mt e.mp w)]

theorem prevW (g : FieldG a c r d m s) (f : Held a c d m s P) (l : 0<t) (u : t<m) :
    ds a P (s+t-m) s = (m-t-1)+J a (trim a d m s P) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  unfold ds
  rw [Gap.add _ (j:=s-1) (by omega) (by omega),
    popfull (fun j e h=>f.earlyW g _ (by omega) h),
    show s-1-(s+t-m)=m-t-1 by omega,←jPop g]
  congr 1
  generalize E3 a P=Q
  have e (x : Nat) : pop Q x (x+1)=bit Q x := by
    rw [pop,pop0 (l:=x) (r:=x) (by intro; omega),ite_eq_left (Nat.le_refl _),Nat.zero_add]
  have v := e (s-1)
  rw [show s-1+1=s by omega] at v; exact v

end
end EvenH

end Twenty
