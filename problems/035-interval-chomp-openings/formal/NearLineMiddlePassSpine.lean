import NearLineMiddlePassCross
import NearLineMiddleProtectedHingeSingle
namespace NearPass.Fold
open Interval NearRim Band
noncomputable section
variable {a c x y i j l r z b t h m : Nat} {P Q : Board}
set_option maxHeartbeats 1300000

open Anchor

structure Back (a c i : Nat) (P : Board) extends Core a c i P where
  size : i≤a-6
  pattern : SpineShape a c P
  high : ∀ x, P x → x<4*a
  endC : ∀ x, 3*a-3≤x → x<3*a → ¬P x

theorem Back.front (s : Size a c) (pr : Pen.Law a c) (f : Back a c i P)
    (law : Hinge.SingleLaw a c) (j : x<3*a) :
    ¬goodAt a c off P x := by
  have := s.width;have := s.offset;have := s.even
  have := f.size
  have no := f.endC (3*a-3) (by omega) (by omega)
  have n := f.endC (3*a-2) (by omega) (by omega)
  by_cases h : x<2*a
  · exact f.spineB s pr f.pattern (refute (f.tail (r:=c-5) s (.inl rfl) n (by simp [no];omega)
      (by omega))) h
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt h)
  by_cases g : c-2≤t
  · intro p
    have z : 2*a+t<3*a-3 := Nat.lt_of_not_ge (fun u=>f.endC _ u j p.1)
    have ne := (f.fullC _ (by omega) z).mp p.1
    obtain ⟨_,q⟩ := f.cReply s g (by omega : t<a-3) (by omega)
    exact refute q.2 p
  by_cases v : t%2=0 ∨ P (3*a+(t-1))
  · exact f.shallow s (by omega) v
  by_cases b : t<c-3
  · exact refute (f.pen s pr b (by omega) no (by omega))
  have e : t=c-3 := by omega
  subst t
  have y : ¬P (3*a+(c-4)) := fun p=>v (.inr ((show 3*a+(c-4)=3*a+(c-3-1) by omega) ▸ p))
  rcases f.shiftEnd s law f.pattern.1 y with a|d
  · exact refute (f.extended s pr f.size f.high no (iff_of_false n (f.endC _ (by omega) (by omega))) a y)
  exact d

theorem Back.next (s : Size a c) (f : Back a c i P)
    (j : 3*a≤x) (u : x+1<3*a+(c-3))
    (d : Domino (duo a c P x (x+1)) (3*a) (3*a+(c-3))) :
    Back a c i (duo a c P x (x+1)) := by
  have := s.width;have := s.offset;have := f.hi
  refine ⟨⟨duoFrame f.toFrame (by omega) (by omega),f.lo,f.hi,f.odd,?_,?_,?_⟩,f.size,⟨d,
    (duoSame (by omega) (by omega) (by omega) (by omega)).mpr f.pattern.2.1,
    fun p=>f.pattern.2.2 p.1.1⟩,fun _ p=>f.high _ p.1.1,fun _ l k p=>f.endC _ l k p.1.1⟩
  · exact fun _ l t=>(duoSame (by omega) (by omega) (by omega) (by omega)).mpr (f.fullB _ l t)
  · intro z l t;exact (duoSame (by omega) (by omega) (by omega) (by omega)).trans (f.fullC _ l t)
  exact fun _ l t e=>(duoSame (by omega) (by omega) (by omega) (by omega)).mpr (f.fullD _ l t e)

theorem spine (s : Size a c) (pr : Pen.Law a c) (f : Back a c i P) : Loss a c off P := by
  have := s.width;have := s.offset
  induction k : pop P (3*a) (3*a+(c-3)) using Nat.strongRecOn generalizing P with
  | ind n ih =>
    apply recursion.mpr
    refine ⟨id,?_⟩
    rintro ⟨x,p⟩
    by_cases l : x<3*a
    · exact f.front s pr (Hinge.singleLaw s (lowLaw s) (Table.highRule s)) l p
    by_cases h : 3*a+(c-1)≤x
    · obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (show 3*a≤x by omega)
      have := f.noD s p.1 (by omega) (f.high _ p.1)
      obtain ⟨z,w⟩ := f.dReply s (by omega : c-1≤t) (by omega) (by have := f.size;omega)
      exact refute w.2 p
    by_cases b : x=3*a+(c-2)
    · exact f.pattern.2.2 (b ▸ p.1)
    by_cases t : x=3*a+(c-3)
    · subst x
      exact refute (f.spineTip s f.pattern (f.endC _ (by omega) (by omega))).2 p
    have := s.even
    obtain ⟨j,d,q,g,y,hx,w⟩ := f.pattern.1.partner (by omega) (by omega) (by omega) p.1
    have step := f.next s d q (w _ (fun _ l v=>duoBefore (by omega) (by omega)))
    have m := duoCount (a:=a) g y (by omega) d (by omega : j<3*a+(c-3))
      (by omega) q (by omega) c
    have j' := both g y (by omega) (by omega) (by omega) (ih _ (by omega) step rfl)
    rcases hx with rfl|rfl
    · exact refute j'.1 p
    exact refute j'.2 p
#print axioms spine

end
end NearPass.Fold
