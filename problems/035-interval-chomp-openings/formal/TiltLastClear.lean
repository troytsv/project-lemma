import TiltLastAir
namespace Screen.DuoPass.FifthHigh
open Interval Layers Current.Wide.Arch
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
namespace Tilt
open UpperShelf
open Screen.Coast
variable {a c k m n r i j l t u v x y z b : Nat} {P Q R : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 4200000



theorem Rich.full (s : Bounds a c k m) (u : Rich a c k m j P)
    (full : ∀ i,1≤i → i≤m-2 → P (3*a+k+i)) (low : lo a P m%2=0)
    (no : ¬Loss a c off (poke a c m P)) :
    ∃ v, 2≤v ∧ v≤m-4 ∧ ¬P (3*a+v) ∧
      cut a c P (3*a-2) (3*a+k+(v+1)) ∧
      Loss a c off (duo a c P (3*a-2) (3*a+k+(v+1))) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e;have :=u.lead.low
  have h :=u.lead.first 1 (by omega) (by omega)
  obtain ⟨v,l,d,g,after⟩:=ZeroRead.lastWith (B:=CrestPass.hole a P) (by omega : 1≤m) h
  have good (i) (a' : v<i) (r : i≤m) : P (3*a+i) := Classical.byContradiction (after i a' r)
  have b : 2≤v := by
    by_cases r : 2≤v
    · exact r
    have one : lo a P m=1 := by
      apply popSingle (x:=1) (by omega) (by omega) h
      intro z b u w
      by_cases p : v<z
      · exact False.elim (after z p (by omega) w)
      omega
    omega
  have r : v≤m-4 := by
    have v₀ : v≠m-3 := by rintro rfl;exact g u.back
    by_cases h : m-2≤v
    · exact False.elim (g (u.tail _ h d))
    omega
  by_cases e : v%2=0
  · exact False.elim (no (u.air s full low false b r e (by simp)
      (iff_of_false g (by decide)) good))
  exact ⟨v,b,r,g,⟨full _ (by omega) (by omega),by unfold D;omega⟩,
    u.air s full low true (by omega : 2≤v+1) (by omega) (by omega) (by intros;omega)
      (iff_of_true (good _ (by omega) (by omega)) rfl) (fun _ l d=>good _ (by omega) d)⟩

theorem Live.clear (s : Bounds a c k m) (u : Live a c k m j P)
    (p : P x) (w : x≠3*a-2) (f : ∃ z,4*a+k+1≤z ∧ z<5*a-2 ∧ ¬D a c x z) :
    Clear a c k P x := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=u.cap _ p;have :=u.lead.low
  obtain ⟨z,l,r,d⟩ := f
  unfold D at d
  by_cases b : x<3*a-2
  · exact generator s u.toBase (by omega) b
  by_cases e : x=3*a-1
  · exact ((u.row _ (by omega) (by omega)).mp p e).elim
  by_cases e : x=3*a
  · subst x
    by_cases low : lo a P m%2=0
    · exact UpperShelf.zeroCut s (u.even low)
    exact zeroCut s u low
  have y : x=3*a+(x-3*a) := by omega
  let i:=x-3*a
  have range : (1≤i ∧ i≤m) ∨ (k<i ∧ i≤k+m) := by unfold i;omega
  rw [y] at p ⊢
  by_cases q : j=i
  · rw [←show j=x-3*a from q] at p ⊢
    have t : pop (fun z => P (3*a+z)) (j+1) (m+1) ≠ 0 := by
      have l : j≤m-2 := by
        apply Nat.le_of_not_gt;intro d
        exact u.lead.first _ (by omega) d (u.tail _ (by omega) (by omega))
      exact fun h=>Rim.popVoid h (by omega : j+1≤m) (by omega) (u.tail m (by omega) (by omega))
    obtain ⟨a₁,b,r,g,w⟩ := popMin t
    have first (v) (l : 1≤v) (h : v<a₁) (p : P (3*a+v)) : v=j := by
      by_cases e : v<j
      · exact (u.lead.first _ l e p).elim
      by_cases d : j<v
      · exact (w _ (by omega) h p).elim
      omega
    by_cases a' : a₁%2=0
    · rw [←q] at range
      exact evenCut s u.toBase p range (by omega) (by omega) a' g (by omega) first
    by_cases low : lo a P m%2=0
    · exact UpperShelf.oddCut s (u.even low) (by omega) (by omega) (by omega) g first
    exact oddCut s u low (by omega) (by omega) (by omega) g first
  exact evenCut s u.toBase p range u.lead.low u.bound u.lead.even u.lead.mem q
    (fun z l r q => (u.lead.first z l r q).elim)
#print axioms Rich.full
#print axioms Live.clear

end Tilt
end
end Screen.DuoPass.FifthHigh

