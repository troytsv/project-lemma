import TinyEightExtra
import EightQuietPairs
namespace Interval.Eight.Regular
open Cube
set_option maxHeartbeats 550000
variable {a g j x y z w : Nat} {P : Board}

structure Bulk (a g j : Nat) (P:Board) : Prop extends Base a g j P where
  cap : ∀ x,P x → x<a+j ∨ 2*a+(j-7)≤x ∧ x<2*a+j
  even : pop P a (a+j)%2=0

structure Small (a g j : Nat) (P:Board) : Prop extends Bulk a g j P where
  roof : ∀ x,P x → x<a+j

structure Step (a g j x y : Nat) (P:Board) : Prop where
  legal : cut a 8 P x y
  low : ∀ t,t<a+j→(duo a 8 P x y t ↔ P t ∧ t≠x ∧ t≠y)
  next : Small a g j (duo a 8 P x y)

theorem Bulk.step (lo:31≤a) (b:Bulk a g j P)
    (xa:a≤x) (ya:a≤y) (xl:x<a+j) (yl:y<a+j)
    (xp:P x) (yp:P y) (ne:x≠y)
    (m:(∀ t,P t→t<a+j) ∨ a+4≤x ∧ x≤a+7 ∨ a+4≤y ∧ y≤a+7 ∨
         (j≤a-5 ∧ (x=a+2 ∨ y=a+2))) :
    Step a g j x y P := by
  have ju:=b.stop
  have jl:=b.start
  have mode:=b.mode
  have legal:cut a 8 P x y:=⟨yp,by unfold D;omega⟩
  have top:∀ t,duo a 8 P x y t → t<a+j:=by
    intro t q
    have :=b.cap t q.1.1
    rcases m with h|h
    · exact h t q.1.1
    unfold duo cut D at q
    omega
  have low:∀ t,t<a+j→(duo a 8 P x y t ↔ P t ∧ t≠x ∧ t≠y):=by
    intro t u
    unfold duo cut D
    by_cases f:P t <;> simp [f] <;> omega
  have d:=popDrop (Q:=cut a 8 P x) xa xl xp (by
    intro t v r;rw [cut];apply and_congr_right;intro _;unfold D;omega)
  have e:=popDrop (Q:=duo a 8 P x y) ya yl legal (by
    intro t v r;rw [duo,cut];apply and_congr_right;intro _;unfold D;omega)
  have ev:=b.even
  refine ⟨legal,low,⟨⟨⟨mode,jl,ju,?_⟩,fun t p=>Or.inl (top t p),by omega⟩,top⟩⟩
  intro t l
  rw [low t (by omega),b.row t l,and_iff_left (by omega)]

theorem Step.quietPlay (lo:31≤a) (o:a%2=1) (s:Step a g j x y P)
    (gone:¬duo a 8 P x y a) (near:brief a (duo a 8 P x y))
    (guard:j=a-3→duo a 8 P x y (a+2)→duo a 8 P x y (2*a-4)→duo a 8 P x y (a+1)) :
    Play a 8 (mark a g) true (cut a 8 P x) :=
  .pick s.legal (quiet lo o pairAny ⟨s.next.toBase,s.next.roof,gone,near,s.next.even,guard⟩)

theorem shortEnd (lo:31≤a) (o:a%2=1) (b:Base a g j P)
    (roof:∀ t,P t→t<a+j) (gone:¬P a)
    (guard:j=a-3→P (a+2)→P (2*a-4)→P (a+1))
    (u:y≤a-6) (p:P y) :
    Play a 8 (mark a g) true (cut a 8 P y) := by
  have l:=b.start
  have r:=b.stop
  have h:=b.mode
  have e:=(b.row _ (by omega)).mp p
  by_cases t:y=0
  · exact flash lo b (.inr t) (Or.inl t)
  by_cases q:y=2 ∨ y=3
  · unfold mark;split
    · exact Quiet.narrow lo o l (by omega) q b.row roof gone guard
    exact Quiet.narrowG lo o l (by omega) q b.row roof gone
  have cap : ∀ x,P x → x<a+j ∨ 2*a+(j-7)≤x ∧ x<2*a+j := fun x s=>.inl (roof x s)
  by_cases i:y=1
  · subst y
    exact (reply lo o b (y:=1) (z:=4) (d:=0) (by unfold fit;omega) cap
      (.inr ⟨gone,rfl,by omega⟩)).1
  exact (reply lo o b (y:=1) (z:=y) (d:=0) (by unfold fit;omega) cap
      (.inr ⟨gone,rfl,u⟩)).2

end Interval.Eight.Regular
