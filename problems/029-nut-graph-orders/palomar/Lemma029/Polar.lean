module

public import Lemma029.SignMoves

@[expose] public section

noncomputable section
open Classical Finset
namespace NutInc

namespace Binary
variable {A : Type} [AddCommGroup A] [Fintype A]
variable {Q : A → Bit} {r : ℝ}

def bil (Q : A → Bit) (a b : A) : Bit := Q (a+b) + Q a + Q b

theorem twoBit (x : Bit) : x+x=0 := by fin_cases x <;> decide

omit [Fintype A] in
theorem bsymm (Q : A → Bit) (x y : A) : bil Q x y = bil Q y x := by
  simp only [bil,add_comm x y,add_right_comm (Q (y+x))]

theorem badd (h : Form Q r) (u v x : A) :
    bil Q (u+v) x = bil Q u x + bil Q v x := by
  unfold bil
  rw [h.quad]
  ring

theorem badd' (h : Form Q r) (x u v : A) :
    bil Q x (u+v) = bil Q x u + bil Q x v := by
  rw [bsymm,badd h,bsymm Q u,bsymm Q v]

theorem bzero (h : Form Q r) (x : A) : bil Q x 0 = 0 := by
  simp [bil,h.base,twoBit]

theorem bself (h : Form Q r) (x : A) : bil Q x x = 0 := by
  simp [bil,h.two,h.base,twoBit]

theorem wzero : weight 0 = 1 := by norm_num [weight,iw]
theorem wsq (x : Bit) : weight x * weight x = 1 := by rw [← wmul,twoBit,wzero]

theorem ortho (h : Form Q r) (x : A) :
    (∑ y, weight (bil Q x y)) = if x=0 then (Fintype.card A:ℝ) else 0 := by
  by_cases e : x=0
  · simp [e,bil,h.base,twoBit,wzero]
  have z := h.dot x 0
  rw [ite_eq_right e] at z ⊢
  simp only [add_zero] at z
  rw [← zero_mul (weight (Q x)),← z,sum_mul]
  apply sum_congr rfl
  intro y _
  rw [bil,add_comm x y,wmul,wmul]; ring

theorem sumW (h : Form Q r) (x : A) :
    (∑ y, weight (Q y)*weight (bil Q x y)) = r*weight (Q x) := by
  rw [← massAt h x,sum_mul]
  apply sum_congr rfl; intro y _
  rw [bil,add_comm x y,wmul,wmul,← mul_assoc,mul_comm (weight (Q y)),mul_assoc,wsq,mul_one]

theorem cancelSelf (h : Form Q r) (x y : A) : x+y=0 ↔ x=y := by
  exact ⟨fun e => add_right_cancel (e.trans (h.two y).symm),fun e => e ▸ h.two y⟩

theorem testFunctional (h : Form Q r) (x : A) (nz : x≠0) : ∃ b, bil Q x b ≠ 0 := by
  by_contra! m
  have e := ortho h x
  simp [nz,m,wzero] at e

theorem onKernel (h : Form Q r) {f x : A} (nz : x≠0) (ne : x≠f) :
    ∃ w, bil Q f w = 0 ∧ bil Q x w ≠ 0 := by
  obtain ⟨a,ha⟩ := testFunctional h x nz
  by_cases af : bil Q f a = 0
  · exact ⟨a,af,ha⟩
  obtain ⟨b,hb⟩ := testFunctional h (x+f) ((cancelSelf h x f).not.mpr ne)
  rw [badd h] at hb
  have eq : ∀ a b : Bit, a≠0 → b≠0 → a=b := by decide +kernel
  by_cases bf : bil Q f b=0
  · rw [bf,add_zero] at hb
    exact ⟨b,bf,hb⟩
  refine ⟨a+b,?_,?_⟩
  · rw [badd' h,eq _ _ af bf,twoBit]
  · rw [badd' h,eq _ _ ha bf,add_comm]; exact hb

theorem twoFunctionals (h : Form Q r) {f x y : A} (nx : x≠0) (ny : y≠0)
    (fx : x≠f) (fy : y≠f) : ∃ w, bil Q f w = 0 ∧ bil Q x w ≠ 0 ∧ bil Q y w ≠ 0 := by
  obtain ⟨a,fa,xa⟩ := onKernel h nx fx
  obtain ⟨b,fb,yb⟩ := onKernel h ny fy
  by_cases ya : bil Q y a = 0
  · by_cases xb : bil Q x b = 0
    · exact ⟨a+b,by rw [badd' h,fa,fb,add_zero],by rw [badd' h,xb,add_zero]; exact xa,
        by rw [badd' h,ya,zero_add]; exact yb⟩
    · exact ⟨b,fb,xb,yb⟩
  · exact ⟨a,fa,xa,ya⟩

end Binary

end NutInc
