import NearLineMiddleFringeFlexMatch
import NearLineMiddleAnchorGapWide
namespace NearPass.Index
open Interval NearRim Hall Band Anchor Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q R : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500

open Anchor.Reserve Switch
namespace Flex

theorem runEq (h:Run P x y) (v:∀ z,x≤z → z<y → (Q z↔P z)) : Run Q x y:=by
  obtain ⟨_,g⟩:=h;exact ⟨_,g.byEq v⟩

theorem matchRight (s : Size a c) (start : r≤b) (upper : b≤y-2) (_u : y≤c-4)
    (e : y%2=0) (_o : b%2=0) (pivot : P (a+b)) (gap : ¬P (a+(b+1)))
    (left : ∀ j,r≤j → j<y → j%2=1 → P (a+j) → P (a+(j-1)))
    (right : Run P (a+(y+1)) (a+(c-3)))
    (g : r%2=0) : EvenMate a c r P := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl
  have S:Match a r (y+1) b P:=by
    refine ⟨start,by omega,_o,pivot,fun j=>j-1,?_⟩
    intro j l v p o
    have n:j≠b+1:=fun d=>gap (d ▸ p)
    dsimp only
    exact ⟨by omega,by omega,by omega,left _ l (by omega) o p,by omega,by intros;omega⟩
  obtain ⟨w,l,v,o,p,f,j⟩:=matchExtend S right
  let h:=fun i=>if i=c-3 then w else f i
  refine ⟨h,?_⟩
  intro i d t q n
  by_cases z:i=c-3
  · subst i
    rw [show h (c-3)=w by unfold h;rw [ite_eq_left rfl]]
    refine ⟨l,v,o,p,?_⟩
    intro k d b m n y
    by_cases a:k=c-3
    · omega
    rw [show h k=f k by unfold h;rw [ite_eq_right a]] at y
    exact False.elim ((j _ d (by omega) m n).2.2.2.2.1 y.symm)
  rw [show h i=f i by unfold h;rw [ite_eq_right z]]
  obtain ⟨i1,i2,i3,i4,i5,i6⟩:=j i d (by omega) q n
  refine ⟨i1,i2,i3,i4,?_⟩
  intro k d b m n y
  by_cases z:k=c-3
  · rw [show h k=w by unfold h;rw [ite_eq_left z]] at y
    exact False.elim (i5 y)
  rw [show h k=f k by unfold h;rw [ite_eq_right z]] at y
  exact i6 _ d (by omega) m n y

end Flex
end
end NearPass.Index
