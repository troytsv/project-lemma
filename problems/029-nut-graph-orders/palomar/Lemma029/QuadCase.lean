module

public import Lemma029.QuadNut
public import Lemma029.Layout
public import Lemma029.NoSwap

@[expose] public section

noncomputable section
open Classical Finset
namespace NutInc

namespace Quad

variable {X Y : Type} [Fintype X] [Fintype Y]
variable {R : Rel X} {S : Rel Y} {r s : ℝ}

variable (F : Good R r) (H : Good S s)

theorem separated [Nonempty X] (p q : Q) (u v : Y)
    (z : ∀ i, (graph F H).Adj (.inl i) (.inr (p,u)) ↔ (graph F H).Adj (.inl i) (.inr (q,v))) :
    p=q := by
  obtain ⟨a⟩ := ‹Nonempty X›
  have k : flip flag p = flip flag q := by
    funext i
    exact Bool.eq_iff_iff.mpr (z (i,a))
  by_contra bad
  have e : shared (flip flag) p q = 10 := by
    rw [← ydiag q]
    unfold shared
    simp only [k]
  rcases yoff p q bad with m|m <;> omega

theorem invariant [Nonempty X] [Nonempty Y] (bal : balance X Y r s) (f : Aut F H) (x : V X Y) :
    color (f x) = color x := by
  have eq : (color : V X Y → Fin 2) = sideOf := by funext w; cases w <;> rfl
  rw [eq]
  refine noExchange _ (nut F H bal) _ (profileZero F H bal) ?_ ?_
    (by simp [L,Q]) (fun _ _ _ _ => Iff.rfl) (separated F H) f x
  · intro i; change -16*(Fintype.card Y:ℝ)<0
    exact mul_neg_of_neg_of_pos (by norm_num) (by positivity)
  · exact fun _ => mul_pos (by norm_num) F.pos

open Nut19

theorem liftFlags [Nonempty X] [Nonempty Y] (bal : balance X Y r s) :
    IsNut (graph F H) ∧ HasVertexOrbits (graph F H) 2 ∧ HasEdgeOrbits (graph F H) 3 := by
  obtain ⟨a⟩ := ‹Nonempty X›
  obtain ⟨b⟩ := ‹Nonempty Y›
  refine ⟨nut F H bal,?_,?_⟩
  · refine ⟨color,?_,fun x y => ⟨vertexTrans F H,?_⟩⟩
    · intro j; fin_cases j
      · exact ⟨.inl (0,a),rfl⟩
      · exact ⟨.inr (0,b),rfl⟩
    · rintro ⟨p,rfl⟩; exact (invariant F H bal p x).symm
  · refine Split.edges _ color (fun {x y u v} => dartTrans F H) (invariant F H bal) ?_
    obtain ⟨c,ac⟩ := F.neighbor a
    obtain ⟨w,bw⟩ := H.neighbor b
    intro z; fin_cases z
    · exact ⟨.inl (0,a),.inl (1,c),⟨by simp [rel,meet,saved.2.1],ac⟩,rfl⟩
    · exact ⟨.inl (0,a),.inr (0,b),saved.2.2.2.2.2.2.1,rfl⟩
    · exact ⟨.inr (0,b),.inr (1,w),⟨by simp [rel,close,saved.2.2.2.2.1],bw⟩,rfl⟩

include F H in
theorem make [Nonempty X] [Nonempty Y] (bal : balance X Y r s)
    (nd : ¬136 ∣ 85*Fintype.card X) : Outside (85*Fintype.card X+136*Fintype.card Y) := by
  obtain ⟨_,vert,edge⟩ := liftFlags F H bal
  refine ⟨V X Y,inferInstance,?_,graph F H,nut F H bal,vert,edge,?_⟩
  · simp [V,L,Q,Fintype.card_prod,Fintype.card_sum]
  · intro grid
    have eq : (sideOf : V X Y → Fin 2) = color := by funext x; cases x <;> rfl
    have h := grid_divides (0:Q) (graph F H) grid (by rw [eq];exact invariant F H bal)
      (separated F H)
    exact nd (by simpa [Q,L,Fintype.card_prod] using h)

open Label

theorem sizes (t : ℕ) (s : ℝ) (h : realizes t s) (ratio : 13*(t:ℝ)=28*s) :
    Outside (85*975+136*t) := by
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  let step := M 13 4 {1,5,8,12} (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have f : realizes 975 224 := by
    have hx := (((K 15).prod (K 5)).prod step).ok
    exact_mod_cast hx
  obtain ⟨U,fu,wu,cu,P,g⟩ := f
  obtain ⟨W,fw,ww,cw,D,k⟩ := h
  have z := make g k (by rw [balance,cu,cw];push_cast;linarith)
    (by rw [cu];decide)
  rw [cu,cw] at z
  exact z

theorem many (h : ℕ) (hh : 1 ≤ h) : Outside (85*975+136*(2*pack (13*h) h)) := by
  obtain ⟨s,⟨U,fu,nu,c,R,g⟩,e⟩ := packReal (13*h) (by omega) h
  refine sizes _ s ⟨Fin 2 × U,inferInstance,inferInstance,
    by rw [Fintype.card_prod,c,Fintype.card_fin],times Eq R,
    by simpa using (diagGood (Fin 2)).timesGood g⟩ ?_
  push_cast at e ⊢
  apply mul_right_cancel₀ (show (h:ℝ) ≠ 0 by positivity)
  linear_combination 2*e

theorem beyond86683 : Outside 86683 := many 1 (by decide)

theorem order86683 : ExistsNutOfOrder 86683 := beyond86683.beyond.valid

end Quad

end NutInc
