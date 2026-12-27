import NearLineMiddlePassPairs
import NearLineMiddleHallRows
namespace NearPass.Switch
open Interval NearRim Hall Band
noncomputable section
variable {a c i j t b l m r x y z d w v h q : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

inductive Trace (P : Board) (l : Nat) : Nat → Nat → Prop
 | empty {m : Nat} : Trace P l l m
 | skip {i m : Nat} : Trace P l i m → ¬P i → Trace P l (i+1) m
 | take {i d m : Nat} : Trace P l i d → 0<d → d≤m → (i-l)%2=d%2 →
     P i → P (i+1) → Trace P l (i+2) m

theorem Trace.lower (u : Trace P l r m) : l≤r := by
  induction u <;> omega

theorem Trace.weaken (u : Trace P l r m) (e : m≤h) : Trace P l r h := by
  induction u with
  | empty => exact .empty
  | skip _ d ih => exact .skip (ih e) d
  | take t p k o a b _ => exact .take t p (by omega) o a b

theorem Trace.byEq (u : Trace P l r m)
    (e : ∀ z,l≤z → z<r → (Q z ↔ P z)) : Trace Q l r m := by
  induction u with
  | empty => exact .empty
  | skip t d ih =>
    have := t.lower
    exact .skip (ih (fun _ l r=>e _ l (by omega))) (fun p=>d ((e _ (by omega) (by omega)).mp p))
  | take t p k o a b ih =>
    have := t.lower
    exact .take (ih (fun _ l r=>e _ l (by omega))) p k o ((e _ (by omega) (by omega)).mpr a)
      ((e _ (by omega) (by omega)).mpr b)

theorem Trace.trim (u : Trace P l r m) (a : l≤i) (b : i≤r) :
    Trace P l i m ∨ ∃ d, l<i ∧ 0<d ∧ d≤m ∧ (i-1-l)%2=d%2 ∧
      Trace P l (i-1) d ∧ P (i-1) ∧ P i := by
  induction u with
  | empty => left;rw [show i=l by omega];exact .empty
  | @skip j n t p ih =>
    by_cases g : i=j+1
    · subst i;exact .inl (.skip t p)
    exact ih (by omega)
  | @take j d n t p k o w v ih =>
    have := t.lower
    by_cases g : i=j+2
    · subst i;exact .inl (.take t p k o w v)
    by_cases h : i=j+1
    · subst i;exact .inr ⟨d,by omega,p,k,o,t,w,v⟩
    rcases ih (by omega) with z|⟨y,b,c,e,r⟩
    · exact .inl (z.weaken k)
    exact .inr ⟨y,b,c,by omega,r⟩

theorem Trace.partner (u : Trace P l r m) (a : l≤x) (b : x<r) (p : P x) :
    ∃ j, l≤j ∧ j+1<r ∧ P j ∧ P (j+1) ∧ (x=j ∨ x=j+1) ∧
      ∀ Q : Board, (∀ z,l≤z → z<r → (Q z ↔ P z ∧ z≠j ∧ z≠j+1)) → Trace Q l r m := by
  induction u with
  | empty => omega
  | @skip j n t d ih =>
    have := t.lower
    have ne : x≠j:=fun g=>d (g ▸ p)
    obtain ⟨y,b,r,g,h,w,e⟩:=ih (by omega)
    exact ⟨y,b,by omega,g,h,w,fun Q m=>.skip (e _ (fun _ l r=>m _ l (by omega)))
      (fun p=>d ((m _ (by omega) (by omega)).mp p).1)⟩
  | @take j d n t u k o w v ih =>
    have := t.lower
    by_cases h : x<j
    · obtain ⟨y,b,r,g,h,f,e⟩:=ih h
      exact ⟨y,b,by omega,g,h,f,fun Q m=>.take (e _ (fun _ l r=>m _ l (by omega))) u k o
        ((m _ (by omega) (by omega)).mpr ⟨w,by omega⟩)
        ((m _ (by omega) (by omega)).mpr ⟨v,by omega⟩)⟩
    refine ⟨j,by omega,by omega,w,v,by omega,?_⟩
    intro Q e
    apply Trace.skip
    · apply Trace.skip
      · apply (t.weaken k).byEq
        intro z l r;rw [e _ l (by omega),and_iff_left (by omega)]
      exact fun p=>((e _ (by omega) (by omega)).mp p).2.1 rfl
    exact fun p=>((e _ (by omega) (by omega)).mp p).2.2 rfl

#print axioms Trace.partner
end
end NearPass.Switch
