import TwentyPivotG
namespace Twenty
open _root_.EvenH
-- GBase
namespace EvenG
open Interval Layers EvenH
noncomputable section
variable {a c r d x y b i j l k t v z n m s q u w p : Nat} {P Q : Board}

abbrev F (a c r d m s : Nat) := FieldG a c r d m s
abbrev GRow (a c d : Nat) := Front a c (inner a d) 0
abbrev Full (a c d : Nat) := Front a c (inner a d) a
abbrev win (a c d m : Nat) := goodAt a c (bell d m)
abbrev lost (a c d m : Nat) := Loss a c (bell d m)
def leftN (m : Nat) (P : Board) := pop P 0 (m-1)
def rightN (d m : Nat) (P : Board) := pop P (d-m) (d+1)

theorem bottom (g : F a c r d m s) (f : Full a c d P) : bot a P=d+5 := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have e : pop P 0 (d+2) = d+2 := by
    rw [popfull (fun j _ h=>f.2.1 _ (by omega) (.inl h)), Nat.sub_zero]
  have u : pop P (d+2) a=3 := by
    have eq : pop P (d+2) a=pop (fun _=>True) (a-3) a := by
      apply Gap.intervalPop _ _ (by omega) (by omega)
      intro z h l
      refine ⟨fun p=>⟨True.intro,(f.1 _ p).resolve_left (by omega),l⟩,fun v=>f.2.1 _ l (.inr v.2.1)⟩
    rw [eq,popfull (fun _ _ _=>True.intro)]; omega
  unfold bot
  rw [Gap.add _ (j:=d+2) (by omega) (by omega),e,u]

theorem shut (j : m-1≤i) (v : i<d-m) (h : P i) : ¬bell d m P :=
  fun z=>z.2.1 i j v h

theorem endOff (h : ¬P (d+1)) : ¬bell d m P := fun z=>h z.2.2.2

theorem bareG (_g : F a c r d m s) (size : ∀ z, P z → z<a) :
    lost a c d m P ↔ ¬bell d m P ∧ bot a P%2=0 := by
  induction n : bot a P using Nat.strongRecOn generalizing P with
  | ind k ih =>
    have step (x) (p : P x) : lost a c d m (cut a c P x) ↔
        ¬bell d m (cut a c P x) ∧ bot a (cut a c P x)%2=0 := by
      have := bd (size _ p) p c
      exact ih _ (by omega) (fun y v => size _ v.1) rfl
    rw [lost,recursion]
    apply and_congr_right; intro m0
    constructor
    · intro w
      by_cases h : k%2=0
      · exact h
      obtain ⟨x,p,e⟩ : ∃ x, P x ∧ ¬cut a c P x (d+1) := by
        by_cases u : P (d+1)
        · exact ⟨_,u,fun t=>t.2 (.inl rfl)⟩
        unfold bot at n
        obtain ⟨x,_,l,p⟩ := popPoint (P:=P) (l:=0) (r:=a) (by omega)
        exact ⟨x,p,fun t=>u t.1⟩
      have := bd (size _ p) p c
      exact False.elim (w ⟨x,p,(step _ p).mpr ⟨endOff e,by omega⟩⟩)
    rintro e ⟨x,p,h⟩
    have := (step x p).mp h
    have := bd (size _ p) p c
    omega

end
end EvenG

-- GPeel
namespace EvenG
open Interval Layers EvenH
noncomputable section
variable {a c r d x y b i j l k t v z n m s q u w p : Nat} {P Q : Board}

theorem guardUp (g : F a c r d m s) (h : a≤x) :
    bell d m (cut a c P x) ↔ bell d m P := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have eq (l u : Nat) (v : u≤a) : pop (cut a c P x) l u=pop P l u :=
    popEq (fun _ _ b=>before (by omega))
  unfold bell
  rw [eq _ _ (by omega),eq _ _ (by omega),before (by omega)]
  have e := forall_congr' (fun j=>imp_congr_right (fun _ : m-1≤j=>imp_congr_right
    (fun l : j<d-m=>not_congr (before (P:=P) (x:=x) (y:=j) (c:=c) (a:=a) (by omega)))))
  rw [e]

def sweep (a c d m : Nat) (P : Board) :=
  ∀ x, x<a → P x → ∃ y, y<a ∧ cut a c P x y ∧
    ¬bell d m (duo a c P x y) ∧ ∀ z, duo a c P x y z → z<a

structure Peeling (a c r d m : Nat) (P : Board) : Prop where
  row : GRow a c d P
  shut : ¬bell d m P
  even : bot a P%2=0
  short : ∀ z, P z → z<2*a+r
  all : sweep a c d m P

theorem sweep.after (g : F a c r d m s) (e : sweep a c d m P) (h : a≤i) :
    sweep a c d m (cut a c P i) := by
  intro x l p
  obtain ⟨y,u,q,k,t⟩ := e _ l p.1
  refine ⟨y,u,⟨(before (by omega)).mpr q.1,q.2⟩,?_,
    fun z b=>t z ⟨⟨b.1.1.1,b.1.2⟩,b.2⟩⟩
  have eq : duo a c (cut a c P i) x y=cut a c (duo a c P x y) i := by
    funext z; apply propext; unfold duo cut; simp only [and_assoc,and_left_comm,and_comm]
  rw [eq,guardUp g h]
  exact k

theorem noBase (g : F a c r d m s) (s : Peeling a c r d m P) (p : win a c d m P x) :
    a≤x := by
  apply Nat.le_of_not_gt; intro u
  obtain ⟨y,l,h,k,v⟩ := s.all _ u p.1
  have := bd u p.1 c; have := bd l h c; have := s.even
  exact (recursion.mp p.2).2 ⟨y,h,(bareG g v).mpr ⟨k,by unfold duo; omega⟩⟩

end
end EvenG

-- GClearing
namespace EvenG
open Interval Layers EvenH
noncomputable section
variable {a c r d x y b i j l k t v z n m s q u w p : Nat} {P Q : Board}
theorem upper (g : F a c r d m s) :
    Clearing a c (bell d m) (Peeling a c r d m) (middle a) (peaks a r) (2*a+r) := by
  have := g.eq; have := g.len; have := g.width; have := g.four
  have := g.even; have := g.dEven; have := g.par
  refine ⟨?_,?_,?_,fun _ s => s.shut,?_,?_,?_⟩
  · intro x h; unfold middle peaks at h; omega
  · intro x y h v; unfold middle peaks at h; unfold D at v; omega
  · intro x y h v; unfold peaks at h; unfold middle at v; unfold D; omega
  · intro Q s x p
    have := noBase g s p; have := s.short x p.1
    unfold middle peaks; omega
  · intro Q s x h _
    unfold middle peaks at h
    refine ⟨s.row.cutAt (by omega),mt (guardUp g (by omega)).mp s.shut,?_,
      fun z p => s.short z p.1,s.all.after g (by omega)⟩
    rw [show bot a (cut a c Q x)=bot a Q from popEq (fun z _ v=>before (by omega))]
    exact s.even
  intro Q s y l p
  unfold peaks at l
  refine ⟨a,⟨by omega,by omega⟩,s.row.2.2 y p _ (.inr (by omega)) (by unfold D; omega),?_⟩
  intro z q; unfold peaks at q; unfold D; omega

theorem peel (g : F a c r d m s) (s : Peeling a c r d m P) :
    Loss a c (bell d m) P ↔ pop P a (2*a)%2=0 ∧ pop P (2*a) (2*a+r)%2=0 := by
  have e : tally (2*a+r) (middle a) P=pop P a (2*a) :=
    Gap.intervalPop _ _ (Nat.zero_le _) (by omega) fun _ _ _ => and_comm
  have z : tally (2*a+r) (peaks a r) P=pop P (2*a) (2*a+r) :=
    Gap.intervalPop _ _ (Nat.zero_le _) (by omega) fun _ _ _ => and_comm
  rw [(upper g).loss s ⟨_,s.short⟩,e,z]


theorem row (f : Full a c d P) : GRow a c d P := ⟨f.1,by intro; omega,f.2.2⟩

theorem headA (g : F a c r d m s) (f : Full a c d P) (p : i≤d+1) : P i := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  exact f.2.1 _ (by omega) (.inl (by omega))

theorem anyHead (g : F a c r d m s) (f : Full a c d P) (p : i≤d+1) :
    P i ∧ bot a (cut a c P i)%2=0 ∧ ¬bell d m (cut a c P i) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have h := headA g f p
  have t := bd (a:=a) (by omega) h c
  have := bottom g f
  refine ⟨h,by omega,?_⟩
  by_cases l : i=m-1
  · intro w
    have e : pop (cut a c P i) 0 (m-1)=m-1 := by
      rw [popfull (fun j _ u=>(before (by omega)).mpr (headA g f (by omega))),Nat.sub_zero]
    have := w.1; omega
  exact shut (i:=m-1) (by omega) (by omega)
    ⟨headA g f (by omega),by unfold D; omega⟩

end
end EvenG

-- GSafe
namespace EvenG
open Interval Layers EvenH
noncomputable section
variable {a c r d x y b i j l k t v z n m s q u w p : Nat} {P Q : Board}

theorem cleaner (_g : F a c r d m s) (p : P i) (u : i<a)
    (wide : ∃ j, j<a ∧ j≠i ∧ P j)
    (all : ∀ z, a≤z → P z → D a c i z)
    (safe : ∀ x, x<a → P x → x≠i → ¬bell d m (duo a c P x i)) :
    sweep a c d m P := by
  intro x h t
  by_cases v : x=i
  · subst x
    obtain ⟨j,l,e,k⟩ := wide
    refine ⟨j,l,(hkeep u l).mpr ⟨k,e⟩,by rw [swapped]; exact safe j l k e,?_⟩
    exact fun z q=>Nat.lt_of_not_ge fun w=>q.1.2 (all z w q.1.1)
  refine ⟨i,u,(hkeep h u).mpr ⟨p,Ne.symm v⟩,safe _ h t v,?_⟩
  exact fun z q=>Nat.lt_of_not_ge fun w=>q.2 (all z w q.1.1)

theorem lateSafe (g : F a c r d m s) (f : Full a c d P) (lo : m≤i) (hi : i≤d+1)
    (h : x<a) : ¬bell d m (duo a c (cut a c P i) x 0) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  let Q := duo a c (cut a c P i) x 0
  have e (y : Nat) (l : 1≤y) (t : y≤d+1) : Q y ↔ y≠i ∧ y≠x := by
    unfold Q duo cut D
    rw [and_iff_right (headA g f t)]
    omega
  intro w
  change bell d m Q at w
  have a0 := w.2.1 (m-1) (by omega) (by omega)
  rw [e _ (by omega) (by omega)] at a0
  have u : x=m-1 := by omega
  by_cases j : 2*m<d
  · have v : m+1<d-m := by omega
    by_cases k : i=m
    · exact w.2.1 _ (by omega) v ((e _ (by omega) (by omega)).mpr (by omega))
    exact w.2.1 m (by omega) (by omega) ((e _ (by omega) (by omega)).mpr (by omega))
  have ht := (e (d+1) (by omega) (by omega)).mp w.2.2.2
  have v : pop Q (d-m) (d+1)+1=pop P (d-m) (d+1) := by
    apply popDrop (x:=i) (by omega) (by omega) (headA g f hi)
    intro y l b
    rw [e y (by omega) (by omega),and_iff_right (headA g f (by omega))]
    omega
  rw [popfull (P:=P) (fun y _ b=>headA g f (by omega))] at v
  have zz : pop Q (d-m) (d+1)%2=0 := w.2.2.1; omega

end
end EvenG

-- GLate
namespace EvenG
open Interval Layers EvenH
noncomputable section
variable {a c r d x y b i j l k t v z n m s q u w p : Nat} {P Q : Board}
theorem lateField (g : F a c r d m s) (f : Full a c d P) (l : c≤i+1) (h : i≤d+1) :
    Peeling a c r d m (cut a c P i) := by
  have := g.eq; have := g.len; have := g.width; have := g.big; have := g.step; have := g.room
  have := g.even; have := g.dEven; have := g.par
  have w := anyHead g f h
  refine ⟨(row f).cutAt (x:=i) (by omega),w.2.2,w.2.1,?_,?_⟩
  · intro z v; have := v.2; unfold D at this; omega
  refine cleaner (i:=0) g ((before (by omega)).mpr (headA g f (by omega))) (by omega)
    ⟨1,by omega,by omega,(before (by omega)).mpr (headA g f (by omega))⟩ ?_ ?_
  · intro z u p; have := p.2; unfold D at *; omega
  exact fun _ h' _ _=>lateSafe g f (by omega) h h'

theorem late (g : F a c r d m s) (f : Full a c d P) (l : c≤i+1) (h : i≤d+1) :
    goodAt a c (bell d m) P i ↔ bs a P 0 i%2=0 ∧ cs a P (i+1-c) i%2=0 := by
  have := g.eq; have := g.len; have := g.width; have := g.big; have := g.step; have := g.room
  have := g.even; have := g.dEven; have := g.par
  have w := anyHead g f h
  have b : pop (cut a c P i) a (2*a)=bs a P 0 i := by
    unfold bs T
    rw [←offsetPop]
    apply Gap.intervalPop _ _ (by omega) (by omega)
    intro z l u; exact and_congr_right fun _ => by unfold D; omega
  have q : pop (cut a c P i) (2*a) (2*a+r)=cs a P (i+1-c) i := by
    unfold cs C
    rw [←offsetPop]
    apply Gap.intervalPop _ _ (by omega) (by omega)
    intro z l u; exact and_congr_right fun _ => by unfold D; omega
  rw [goodAt,and_iff_right w.1,peel g (lateField g f l h),b,q]

theorem zero (g : F a c r d m s) (f : Full a c d P) :
    goodAt a c (bell d m) P 0 ↔ bs a P r a%2=0 := by
  have := g.eq; have := g.len; have := g.width; have := g.big; have := g.step; have := g.room
  have := g.even; have := g.dEven; have := g.par
  have w := anyHead g f (i:=0) (by omega)
  have b : pop (cut a c P 0) a (2*a)=bs a P r a := by
    unfold bs T
    rw [←offsetPop]
    apply Gap.intervalPop _ _ (by omega) (by omega)
    intro z l u; exact and_congr_right fun _ => by unfold D; omega
  have q (y) (l : a≤y) (p : cut a c P 0 y) : a+r≤y ∧ y<2*a := by
    have := p.2; unfold D at this; omega
  have t : Peeling a c r d m (cut a c P 0) := by
    refine ⟨(row f).cutAt (x:=0) (by omega),w.2.2,w.2.1,?_,?_⟩
    · intro z p; have := p.2; unfold D at this; omega
    refine cleaner (i:=d+1) g
      ⟨headA g f (by omega),by unfold D; omega⟩ (by omega)
      ⟨1,by omega,by omega,headA g f (by omega),by unfold D; omega⟩ ?_ ?_
    · intro z u p; have := q z u p; unfold D; omega
    exact fun _ _ _ _=>endOff fun t=>t.2 (.inl rfl)
  rw [goodAt,and_iff_right w.1,peel g t,b,pop0 (by
    intro z l h p; have := q z (by omega) p; omega),and_iff_left (by decide)]


#print axioms late
#print axioms zero

end
end EvenG

-- GOne
namespace EvenG
open Interval Layers EvenH
noncomputable section
variable {a c r d x y b i j l k t v z n m s q u w p : Nat} {P Q : Board}

def shield (d m : Nat) (P : Board) :=
  (∀ j, m-1≤j → j<d-m → ¬P j) ∧ rightN d m P%2=0 ∧ P (d+1)

theorem bellIff : bell d m P ↔ leftN m P%2=1 ∧ shield d m P := Iff.rfl

theorem noTail (g : F a c r d m s) (h : x<m-1) :
    shield d m (cut a c P x) ↔ shield d m P := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have keep (i : Nat) (l : m-1≤i) (u : i≤d+1) : cut a c P x i ↔ P i :=
    and_iff_left (by unfold D; omega)
  have k : rightN d m (cut a c P x)=rightN d m P :=
    popEq (fun _ l u=>keep _ (by omega) (by omega))
  unfold shield
  rw [k,keep _ (by omega) (by omega)]
  exact and_congr_left fun _=>forall_congr' fun _=>imp_congr_right fun l=>imp_congr_right
    fun u=>not_congr (keep _ l (by omega))

abbrev nUpper (a : Nat) (P : Board) := pop P a (2*a)
structure Arm (a c r d m : Nat) (lowSide : Bool) (P : Board) : Prop where
  row : GRow a c d P
  lim : ∀ z, P z → z<2*a
  part : ∀ z, a≤z → P z → if lowSide then z<a+(m-1) else a+r≤z

def armRule (a d m : Nat) (lowSide : Bool) (P : Board) :=
  ¬bell d m P ∧ bot a P%2=nUpper a P%2 ∧
    (bot a P%2=0 ∨ lowSide=true ∧ shield d m P)

variable {bL : Bool}

theorem Arm.small (f : Arm a c r d m bL P) (x) : Arm a c r d m bL (cut a c P x) :=
  ⟨f.row.cutAt (by omega),fun _ p=>f.lim _ p.1,fun _ l p=>f.part _ l p.1⟩

theorem sameUpper (g : F a c r d m s) (f : Arm a c r d m true P) (l : m-1≤x) (u : x<a) :
    nUpper a (cut a c P x)=nUpper a P := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  apply popEq
  intro z h k
  refine ⟨And.left,fun p=>⟨p,?_⟩⟩
  have v := f.part z h p
  simp only [ite_true] at v; unfold D; omega

theorem dropU (h : a≤x) (k : x<2*a) (p : P x) :
    nUpper a (cut a c P x)+1=nUpper a P ∧ bot a (cut a c P x)=bot a P := by
  exact ⟨popDrop h k p (fun _ _ l=>and_congr_right fun _=>by unfold D; omega),
    popEq (fun _ _ v=>before (by omega))⟩

end
end EvenG

-- GArm
namespace EvenG
open Interval Layers EvenH
noncomputable section
variable {a c r d x y b i j l k t v z n m s q u w p : Nat} {P Q : Board}

variable {bL : Bool}

theorem armNo (g : F a c r d m s) (f : Arm a c r d m bL P)
    (h : armRule a d m bL P) (v : P x) : ¬armRule a d m bL (cut a c P x) := by
  rintro ⟨q,z,w⟩
  obtain ⟨l,u,t⟩ := h
  by_cases e : a≤x
  · have := dropU (c:=c) e (f.lim _ v) v; omega
  have n := bd (Nat.lt_of_not_ge e) v c
  cases bL with
  | false => simp at t w; omega
  | true =>
    by_cases h : x<m-1
    · rw [noTail g h] at w
      have o : shield d m P := by
        by_cases p : bot a P%2=0
        · exact (w.resolve_left (by omega)).2
        exact (t.resolve_left p).2
      have k := popDrop (Q:=cut a c P x) (Nat.zero_le _) h v
        (fun _ _ j=>hkeep (by omega) (by have := g.width; have := g.step; omega))
      rw [bellIff,noTail g h] at q
      rw [bellIff] at l
      have a0 : leftN m P%2≠1 := fun h=>l ⟨h,o⟩
      have a1 : leftN m (cut a c P x)%2≠1 := fun h=>q ⟨h,o⟩
      unfold leftN at *; omega
    rw [sameUpper g f (by omega) (by omega)] at z; omega

theorem armOdd (g : F a c r d m s) (f : Arm a c r d m bL P)
    (l : lost a c d m P) (o : bot a P%2=1) (u : a≤x) (v : P x) :
    bL=true ∧ shield d m P := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have w := (recursion.mp l).2
  have n := f.lim x v
  cases bL with
  | false =>
    have p : P (d+1) := by
      have t : a+r≤x := f.part _ u v
      exact f.row.2.2 x v _ (.inl (by omega)) (by unfold D; omega)
    have e := bd (a:=a) (by omega) p c
    refine False.elim (w ⟨_,p,(bareG g ?_).mpr ⟨endOff fun h=>h.2 (.inl rfl),by omega⟩⟩)
    intro z h; apply Nat.lt_of_not_ge; intro b
    have t : a+r≤z := f.part z b h.1
    have := f.lim z h.1
    exact h.2 (by unfold D; omega)
  | true =>
    refine ⟨rfl,?_⟩
    apply Classical.byContradiction; intro y
    have p : P 0 := by
      have t : x<a+(m-1) := f.part _ u v
      exact f.row.2.2 x v _ (.inl (by omega)) (by unfold D; omega)
    have e := bd (a:=a) (by omega) p c
    apply w; refine ⟨_,p,(bareG g ?_).mpr ⟨?_,by omega⟩⟩
    · intro z h; apply Nat.lt_of_not_ge; intro b
      have t : z<a+(m-1) := f.part z b h.1
      exact h.2 (by unfold D; omega)
    rw [bellIff,noTail g (by omega)]; exact fun h=>y h.2

end
end EvenG

-- GArmLoss
namespace EvenG
open Interval Layers EvenH
noncomputable section
variable {a c r d x y b i j l k t v z n m s q u w p : Nat} {P Q : Board}

theorem armLoss {bL : Bool} (g : F a c r d m s) (f : Arm a c r d m bL P) :
    lost a c d m P ↔ armRule a d m bL P := by
  induction h : count P (2*a) using Nat.strongRecOn generalizing P with
  | ind n ih =>
    have step (x) (p : P x) : lost a c d m (cut a c P x) ↔ armRule a d m bL (cut a c P x) :=
      ih _ (h ▸ dropSize a c p _ (f.lim _ p)) (f.small x) rfl
    constructor
    · intro w
      have v := recursion.mp w
      by_cases top : ∃ x, a≤x ∧ P x
      · obtain ⟨x,k,p⟩ := top
        by_cases b : bot a P%2=0
        · by_cases z : nUpper a P%2=0
          · exact ⟨v.1,by omega,.inl b⟩
          have e := dropU (c:=c) k (f.lim _ p) p
          exact False.elim (v.2 ⟨_,p,(step _ p).mpr
            ⟨mt (guardUp g k).mp v.1,by omega,.inl (by omega)⟩⟩)
        have z := armOdd g f w (by omega) k p
        by_cases t : nUpper a P%2=1
        · exact ⟨v.1,by omega,.inr z⟩
        obtain ⟨rfl,_,_,p⟩ := z
        have := g.eq; have := g.len; have := g.big
        have := g.room
        have q := bd (a:=a) (by omega) p c
        refine False.elim (v.2 ⟨_,p,(step _ p).mpr ⟨endOff fun j=>j.2 (.inl rfl),?_,.inl (by omega)⟩⟩)
        rw [sameUpper g f (by omega) (by omega)]; omega
      have q : ∀ z, P z → z<a := fun _ p=>Nat.lt_of_not_ge fun h=>top ⟨_,h,p⟩
      have e := ((bareG g q).mp w).2
      have t : nUpper a P=0 := pop0 (fun _ l _ p=>top ⟨_,l,p⟩)
      exact ⟨v.1,by omega,.inl e⟩
    intro e; apply recursion.mpr
    exact ⟨e.1,fun ⟨x,p,h⟩=>armNo g f e p ((step _ p).mp h)⟩

theorem armEven {bL : Bool} (g : F a c r d m s) (f : Arm a c r d m bL P)
    (h : ¬bell d m P) (b : bot a P%2=0) (u : nUpper a P%2=0) : lost a c d m P :=
  (armLoss g f).mpr ⟨h,by omega,.inl b⟩

#print axioms armLoss

end
end EvenG

end Twenty
