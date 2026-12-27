import NearLineMiddleFlexCFull
import NearLineMiddleFlexCShift
import NearLineMiddleFlexCGap
import NearLineMiddlePassCanSpec
namespace NearPass.Index
open Interval NearRim Band Fold
noncomputable section
variable {a c x y i j l r z b t h m n w : Nat} {P Q R : Board}
set_option maxHeartbeats 1900000
theorem flexCLaw (s : Size a c) (wl : Switch.WideLaw a c) (ox : Switch.OddExit a c)
    (sl : SpurLaw a c) (cl : CanLaw a c) : FlexCLaw a c := by
  intro P i t f _ bad top u
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.hi;have := f.odd
  by_cases y : t%2=0 ∨ P (3*a+(t-1))
  · exact f.shallow s u y
  have o : t%2=1 := by omega
  have n : ¬P (3*a+(t-1)) := fun v=>y (.inr v)
  by_cases e : t=c-3 ∧ i=a-4
  · obtain ⟨rfl,rfl⟩:=e
    exact smallEnd s f.toCore f.noneY f.blank
  by_cases e' : t<c-3 ∧ (i≠a-4 ∨ c-5≤t)
  · exact refute (f.pen s (pen s) (by omega) o f.blank (by omega))
  rcases Flex.lastFault (P:=P) (a:=a) (n:=t) (w:=2) o (by omega) rfl with al | ⟨w,l,h,d,z,m⟩
  case inr => exact Flex.switchPair s f u o n l h d z m
  by_cases p : 3≤t ∧ P (3*a+1)
  · rcases Flex.onset o p.1 p.2 al with g | ⟨w,l,h,d,g,v,b⟩
    · by_cases r : t=c-3
      · subst t;rw [show c-3-1=c-4 by omega] at g n
        exact Flex.front s f g n
      have e : i=a-4 := by omega
      subst i
      rw [←Nat.sub_add_cancel (by omega : 1≤t)]
      rcases top with ⟨x,_⟩|⟨x,_⟩
      · exact Flex.fullZero s sl f (by omega) g n x (by omega) (by omega)
      exact Flex.fullFour s f x (by omega) g n (by omega) (by omega)
    rcases top with ⟨_,j⟩|⟨x,_,rfl⟩
    · exact False.elim (bad (Flex.onsetBad s l (by omega) d g v b j))
    exact Flex.onsetWin s wl ox f x l h (by omega) d g v b
  have row : pairs P (3*a) (3*a+(t-1)) := by
    intro z l r d
    by_cases q : z=3*a
    · subst z;exact iff_of_false f.origin (fun v=>p ⟨by omega,v⟩)
    exact al _ (by omega) r (by omega)
  rcases top with ⟨x,_⟩|⟨x,_,rfl⟩
  · by_cases q : i=a-4
    · subst i;exact hingeEnd s f.toCore (Switch.guarded s) f.blank
        (iff_of_false f.noneY x) (by omega) u o n row
    have r : t=c-3 := by omega
    subst t;rw [show c-3-1=c-4 by omega] at row n
    exact refute (f.extended s (pen s) (by omega) f.roof f.blank (iff_of_false f.noneY x) row n)
  by_cases q : t=1
  · subst t;exact Flex.one s f x
  exact cl f.toCore f.roof (f.tip rfl) x (iff_of_false f.blank f.noneY)
    (by omega) o (by omega) n row

#print axioms flexCLaw
end
end NearPass.Index
