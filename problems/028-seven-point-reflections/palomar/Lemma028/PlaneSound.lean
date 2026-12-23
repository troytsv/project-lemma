module

public import Lemma028.PlaneBound

@[expose] public section

namespace ZoneSeven
open Seven Finset Reflection019

private theorem switch {B : Plane} {t a b x y : ℤ}
    (bad : Bad (support B t a b)) (ne : x ≠ 0 ∨ y ≠ 0) (par : x*b = y*a)
    (c : ℤ) : Bad (support B c x y) := by
  have scales : ∃ p q : ℤ, p ≠ 0 ∧ q ≠ 0 ∧ p*a=q*x ∧ p*b=q*y := by
    by_cases hx : x=0
    · have hy := ne.resolve_left (not_ne_iff.mpr hx)
      have ha : a = 0 := (mul_eq_zero.mp (by rw [← par,hx,zero_mul] : y*a=0)).resolve_left hy
      have hb := (axes bad).resolve_left (not_ne_iff.mpr ha)
      exact ⟨y,b,hy,hb,by rw [ha,hx,mul_zero,mul_zero],mul_comm _ _⟩
    · have ha : a ≠ 0 := by
        intro ha
        have h : b=0 := (mul_eq_zero.mp (by rw [par,ha,mul_zero] : x*b=0)).resolve_left hx
        exact ((axes bad).resolve_left (not_ne_iff.mpr ha)) h
      exact ⟨x,a,hx,ha,mul_comm _ _,by rw [par,mul_comm]⟩
  obtain ⟨p,q,hp,hq,ha,hb⟩ := scales
  have eq : (support B t a b).image (affine (q*c) p) =
      (support B c x y).image (affine (p*t) q) := by
    rw [support,support,image_image,image_image]
    apply image_congr
    intro u _
    simp only [Function.comp_apply,affine,value]
    linear_combination u.1 * ha + u.2 * hb
  have bh := bad.scale (q*c) hp
  rw [eq] at bh
  exact bh.pull hq

private theorem same_sign (B : Plane) (i j : ℕ) :
    support B 0 i j = pts (labels B i j) := by
  ext z
  simp only [support,mem_image,List.mem_toFinset,mem_pts,labels,List.mem_map]
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨_,⟨x,hx,rfl⟩,by simp [value]⟩
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨x,hx,by simp [value]⟩

private theorem opposite_sign (B : Plane) (i j : ℕ) (h : ∀ x ∈ B, x.2 ≤ 20) :
    support B (20*j) i (-(j:ℤ)) = pts (B.map fun p => i*p.1+j*(20-p.2)) := by
  ext z
  simp only [support,mem_image,List.mem_toFinset,mem_pts,List.mem_map]
  constructor
  · rintro ⟨x,hx,rfl⟩
    refine ⟨_,⟨x,hx,rfl⟩,?_⟩
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_sub (h _ hx),value]
    norm_num
    ring
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    refine ⟨x,hx,?_⟩
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_sub (h _ hx),value]
    norm_num
    ring

/-- No horizontal, vertical, or negatively oriented direction is omitted. -/
theorem sound (B : Plane) (w h : ℕ) (pass : planeCheck (B,w,h) = true)
    (t a b : ℤ) : ¬Bad (support B t a b) := by
  intro bad
  simp only [planeCheck,grid,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,List.all_eq_true,
    List.mem_range] at pass
  obtain ⟨⟨⟨⟨len,hh⟩,hb⟩,many⟩,checks⟩ := pass
  obtain ⟨r,s,ne,hr,hs,par⟩ := ray hb many bad
  obtain ⟨i,j,hi,hj,cop,direction⟩ := signed ne par
  have nonzero : (i:ℤ) ≠ 0 ∨ (j:ℤ) ≠ 0 := by
    by_contra! hz
    rw [show i = 0 by omega, show j = 0 by omega] at cop
    exact (by decide : Nat.gcd 0 0 ≠ 1) cop
  have pass := checks i (by omega) j (by omega)
  simp only [atSlope,cop,bne_self_eq_false,Bool.false_eq_true,ite_false,Bool.and_eq_true,Bool.or_eq_true,
    beq_iff_eq] at pass
  rcases direction with d|⟨ni,nj,d⟩
  · have hyp := switch bad nonzero d 0
    rw [same_sign] at hyp
    exact leaf_sound (by simpa only [labels,List.length_map] using len) pass.1 hyp
  · have hyp := switch bad (y:=-(j:ℤ)) (Or.inl (by omega)) d (20*j)
    rw [opposite_sign _ _ _ (fun x hx => (hb x hx).2.trans hh)] at hyp
    exact leaf_sound (by simpa only [List.length_map] using len) (pass.2.resolve_left
      (not_or.mpr ⟨ni,nj⟩)) hyp

end ZoneSeven
