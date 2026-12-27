import TinyEightRead
import TinyEightNextEnd

namespace Interval.Eight.Regular
open Cube
variable {a j y z d n m g : Nat} {Q P : Board} {J : Mark}

/-- The central interval has code 13. The reply to a+1 uses code 14. -/
def tag (a x : Nat) : Nat :=
  if x<6 then x else if x<a-7 then 13 else if x<a then x-(a-13) else 14

def form (g j y z d : Nat) : Prop :=
  (j=13 ∨ 6≤j ∧ j≤13-g) ∧ (z=13 ∨ z≠j) ∧
   ((y=1 ∧ 4≤z ∧ z≤13 ∧ d=0) ∨ (y=2 ∧ z=4 ∧ d=2) ∨
    (y=13 ∧ 6≤z ∧ z≤14 ∧ z≠11 ∧ (g≠4 ∨ z≠10 ∨ j=9) ∧ d=6))

def on (j y z d i : Nat) : Prop :=
  if i<13 then i≠j ∧ i≠y ∧ i≠z else i<13+d ∧ (z≠14 ∨ i≠14)

def center (x : Nat) := if x=13 then 1 else 0
def parity (j y z : Nat) := (center j + center y + center z)%2

def ends (a j y z d : Nat) (P : Board) : Prop :=
  (∀ x,x<a → (P x ↔ x≠j ∧ x≠y ∧ x≠z)) ∧
  (∀ x,a≤x → (P x ↔ x<a+d ∧ x≠z))

def fit (a g j y z d : Nat) : Prop :=
  (g=3 ∨ g=4) ∧ 14≤j ∧ j≤a-g ∧ z≠j ∧
   ((y=1 ∧ 4≤z ∧ z<a ∧ d=0) ∨ (y=2 ∧ z=4 ∧ d=2) ∨
    (y=6 ∧ 7≤z ∧ (z<a ∨ z=a+1) ∧ z≠a-2 ∧ (g≠4 ∨ z≠a-3 ∨ j=a-4) ∧ d=6))

theorem bounds (lo:31≤a) (i:Nat) :
    (i<6 ∧ tag a i=i) ∨ (6≤i ∧ i<a-7 ∧ tag a i=13) ∨
    (a-7≤i ∧ i<a ∧ tag a i=i-(a-13)) ∨ (a≤i ∧ tag a i=14) := by
  unfold tag
  split <;> first | omega | split <;> first | omega | split <;> omega

set_option maxHeartbeats 1500000
theorem shape (lo:31≤a) (f:fit a g j y z d) :
    form g (tag a j) (tag a y) (tag a z) d := by
  rcases f with ⟨hg,l,u,q,v⟩
  have j0:=bounds lo j
  have z0:=bounds lo z
  refine ⟨by omega,?_,?_⟩
  · have zbound:4≤z ∧ z≤a+1:=by omega
    clear v
    omega
  rcases v with ⟨rfl,h,n,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,h,n,ne,t,rfl⟩
  · exact Or.inl ⟨by simp [tag],by omega,by omega,rfl⟩
  · exact Or.inr (Or.inl ⟨by simp [tag],by simp [tag],rfl⟩)
  · exact Or.inr (Or.inr ⟨by unfold tag;rw [ite_eq_right (by omega),ite_eq_left (by omega)],
      by omega,by omega,by omega,by omega,rfl⟩)

theorem tag_slot (lo:31≤a) (i t:Nat) (v:i<13) : cell a i=t ↔ i=tag a t := by
  have := bounds lo t
  unfold cell
  split <;> omega

theorem word (lo:31≤a) (f:fit a g j y z d) (b:ends a j y z d P) {i:Nat} (h:i<19) :
    P (cell a i) ↔ on (tag a j) (tag a y) (tag a z) d i := by
  by_cases t:i<13
  · rw [b.1 _ (by unfold cell;split <;> omega),on,ite_eq_left t]
    simp only [Ne,tag_slot lo i _ t]
  rw [b.2 _ (by unfold cell;split <;> omega),on,ite_eq_right t]
  have hz : z<a ∨ z=a+1 := by unfold fit at f;omega
  have ez:=bounds lo z
  unfold cell;split <;> omega

theorem tr (_lo:31≤a) (f:fit a g j y z d) (b:ends a j y z d P) :
    Roof a P := by
  unfold fit at f
  intro i p
  by_cases h:a≤i
  · have :=((b.2 _ h).mp p).1;omega
  omega

theorem many (lo:31≤a) (f:fit a g j y z d) (b:ends a j y z d P) :
    3≤pop P 6 (a-16) := by
  have req : 14≤j ∧ y≤6 := by unfold fit at f;omega
  let Q := fun x=>P x ∨ x=z
  have e : pop Q 8 12=12-8 := popfull (fun x l u=>by
    by_cases p:x=z
    · exact Or.inr p
    exact Or.inl ((b.1 _ (by omega)).mpr (by omega)))
  have h : pop P 8 12=4 ∨ pop P 8 12+1=4 := by
    by_cases p:8≤z ∧ z<12
    · right
      rw [show 4=pop Q 8 12 by omega]
      refine popDrop p.1 p.2 (show Q z from Or.inr rfl) ?_
      intro i l u
      rw [b.1 i (by omega)]
      unfold Q
      rw [b.1 i (by omega)]
      omega
    left
    rw [show 4=pop Q 8 12 by omega]
    apply popEq;intro i l u
    exact (or_iff_left (by omega)).symm
  have q:=Rim.popAdd P (show 6≤8 by omega) (show 8≤a-16 by omega)
  have m:=monoPop (l:=8) P (show 12≤a-16 by omega)
  omega

theorem drop (a t:Nat) (lo:31≤a) (h:6≤t→t<a-7→P t) :
    pop (fun x=>P x ∧ x≠t) 6 (a-7)+center (tag a t) = pop P 6 (a-7) := by
  by_cases q:6≤t ∧ t<a-7
  · rw [show center (tag a t)=1 by have := bounds lo t;unfold center;split <;> omega]
    exact popDrop q.1 q.2 (h q.1 q.2) (fun _ _ _=>Iff.rfl)
  rw [show center (tag a t)=0 by have := bounds lo t;unfold center;split <;> omega,Nat.add_zero]
  exact popEq fun x g t=>and_iff_left (by omega)

theorem mid (lo:31≤a) (o:a%2=1) (f:fit a g j y z d) (b:ends a j y z d P) :
    pop P 6 (a-7)%2=parity (tag a j) (tag a y) (tag a z) := by
  unfold fit at f
  have x:=drop (P:=fun _=>True) a j lo (by simp)
  have v:=drop (P:=fun t=>True ∧ t≠j) a y lo (by intro _ _;exact ⟨trivial,by omega⟩)
  have r:=drop (P:=fun t=>(True ∧ t≠j) ∧ t≠y) a z lo (by intro _ _;exact ⟨⟨trivial,by omega⟩,by omega⟩)
  have m:=popfull (P:=fun _=>True) (l:=6) (r:=a-7) (by simp)
  have e : pop P 6 (a-7)=pop (fun t=>((True ∧ t≠j) ∧ t≠y) ∧ t≠z) 6 (a-7) := by
    apply popEq;intro i h u;rw [b.1 _ (by omega)]
    simp [and_assoc]
  unfold parity
  omega

end Interval.Eight.Regular
