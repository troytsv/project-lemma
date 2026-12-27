import NearLineMiddleFringeReserveSpec
import NearLineMiddleFringeRail
namespace NearPass.Index
open Interval NearRim Hall Band Anchor Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q R : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500

open Anchor.Reserve Switch

theorem runSkip (p : Run P x y) (h:¬P y) : Run P x (y+1) :=by
  obtain ⟨_,v⟩:=p;exact ⟨_,.skip v h⟩

theorem runTake (p : Run P x y) (h:P y) (n:P (y+1)) : Run P x (y+2) :=by
  obtain ⟨d,v⟩:=p
  obtain ⟨t,g,w,o⟩:∃ t,d≤t ∧ 0<t ∧ (y-x)%2=t%2:=by
    exact ⟨2*d+2+(y-x)%2,by omega,by omega,by omega⟩
  exact ⟨t,.take (v.weaken g) w (Nat.le_refl _) o h n⟩

theorem runBlank (b:z≤x) (h:∀ i,z≤i → i<x → ¬P i) : Run P z x :=by
  induction x with
  | zero =>rw [show z=0 by omega];exact ⟨0,.empty⟩
  | succ x ih =>
    by_cases t:z≤x
    · exact runSkip (ih t (fun i j v=>h _ j (by omega))) (h _ t (by omega))
    rw [show z=x+1 by omega];exact ⟨0,.empty⟩

theorem runEarlier (p:Run P x y) (b:z≤x) (empty:∀ i,z≤i → i<x → ¬Q i)
    (eq:∀ i,x≤i → i<y → (Q i↔P i)) : Run Q z y :=by
  obtain ⟨_,t⟩:=p
  have h:=t.byEq eq
  clear eq t
  induction h with
  | empty=>exact runBlank b empty
  | skip _ g ih=>exact runSkip ih g
  | take _ _ _ _ j k ih=>exact runTake ih j k

theorem runSuffix (p:Run P x y) :
    ∃ t,x≤t ∧ t≤y ∧ t%2=y%2 ∧ (t=x ∨ ¬P (t-1)) ∧ ∀ z,t≤z → z<y → P z :=by
  obtain ⟨_,h⟩:=p
  induction h with
  | empty=>exact ⟨_,Nat.le_refl _,Nat.le_refl _,rfl,.inl rfl,by intros;omega⟩
  | @skip i m e v _ =>
    have :=e.lower
    exact ⟨i+1,by omega,by omega,rfl,.inr (by rw [Nat.add_sub_cancel];exact v),by intros;omega⟩
  | @take i d m _ _ _ _ j k ih =>
    obtain ⟨t,b,g,o,n,v⟩:=ih
    refine ⟨t,b,by omega,by omega,n,?_⟩
    intro z b e
    by_cases g:z<i
    · exact v _ b g
    rcases show z=i ∨ z=i+1 by omega with rfl|rfl <;> assumption

end
end NearPass.Index
