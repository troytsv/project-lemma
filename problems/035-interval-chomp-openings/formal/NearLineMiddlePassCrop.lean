import NearLineMiddlePassCorner
namespace NearPass.Fold
open Interval NearRim Band
noncomputable section
variable {a c x y i j l r z b t h m : Nat} {P Q : Board}
set_option maxHeartbeats 1300000

open Anchor

theorem evenStrip (d : Domino P l r) (e : r%2≠l%2) : pop P l r%2=0 := by
  obtain ⟨x,u,v,w,h,g,t⟩ := d
  rw [Gap.add _ (j:=x+1) (by omega) (by omega),pop,ite_eq_left u,bit0 g]
  have := h.even w; have := t.even (by omega);omega

theorem crop (d : Domino P l r) (e : r%2≠l%2) (b : l≤t) (o : t%2=r%2)
    (w : pop P t r%2=0) (eq : ∀ z, l≤z → z<r → (Q z ↔ P z ∧ t≤z)) :
    Domino Q l r := by
  obtain ⟨x,j,k,h,p,g,v⟩ := d
  by_cases z : x<t
  · refine ⟨x,j,k,h,?_,fun q=>g ((eq _ j k).mp q).1,?_⟩
    · intro i m n c;rw [eq _ m (by omega),eq _ (by omega) (by omega),p _ m n c]
      exact and_congr_right (fun _=>by omega)
    intro i m n c;rw [eq _ (by omega) n,eq _ (by omega) (by omega),v _ m n c]
    exact and_congr_right (fun _=>by omega)
  have no : ¬P t := by
    intro y
    have := (p.sub (i:=t+1) (j:=x) (by omega) (by omega) (by omega)).even (by omega)
    have := v.even (by omega)
    rw [Gap.add _ (j:=x+1) (by omega) (by omega),pop,ite_eq_left (show t≤x by omega),
      bit0 g,Gap.add _ (j:=t+1) (by omega) (by omega),pop,ite_eq_left (Nat.le_refl _),
      bit1 y,pop0 (l:=t) (by intro i j k;omega)] at w
    omega
  refine ⟨x,j,k,h,?_,fun q=>g ((eq _ j k).mp q).1,
    v.byEq (by omega) (by intro i a b;rw [eq _ (by omega) b];exact and_iff_left (by omega))⟩
  intro i m n c
  rw [eq _ m (by omega),eq _ (by omega) (by omega),p _ m n c]
  exact and_congr_right (fun f=>by have : i+1≠t := fun g=>no (g ▸ f);omega)

#print axioms crop

end
end NearPass.Fold
