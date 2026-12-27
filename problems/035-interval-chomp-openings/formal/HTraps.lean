import HGridX
namespace EvenH
open Interval Layers
open EvenBase (triple)
noncomputable section
variable {a c r d x y b i j l k t v z n : Nat} {P Q : Board}
variable {m s q : Nat}

theorem cutJ (a c : Nat) (P : Board) : J a (cut a c P (a-1))=0 :=
  bit0 (fun t=>t.2 (.inl rfl))

theorem trap (_g : FieldG a c r d m s) (w : Wn a P 0 m%2=0)
    (v : Wn a P 1 (m+1)%2=0) : clue a m P := by
  by_cases e : Xn P m%2=0
  · exact ⟨m,.inr (.inl ⟨rfl,w,e⟩)⟩
  exact ⟨m+1,.inr (.inr ⟨rfl,v,by omega⟩)⟩

theorem Crown.cutJ (g : FieldG a c r d m s) (f : Crown a c d m P) :
    clue a m (cut a c P (a-1)) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  by_cases u : P a
  · refine ⟨2,.inl ⟨by omega,by omega,?_,?_⟩⟩
    · rw [nextW g (by omega) rfl]
      have v (x) (l : a+0≤x) (h : x<a+2) : P x := by
        by_cases z : x=a
        · exact z.symm ▸ u
        rw [show x=a+1 by omega]; exact f.band _ (by omega) (by omega)
      unfold Wn; rw [popfull v]; omega
    rw [keepX (by omega),crownX f (by omega),EvenH.cutJ]
  refine ⟨1,.inl ⟨by omega,by omega,?_,?_⟩⟩
  · rw [nextW g (by omega) rfl]
    unfold Wn; rw [Nat.add_zero,bitPop,bit0 u]
  rw [keepX (by omega),crownX f (by omega),EvenH.cutJ]

theorem Crown.cutW (g : FieldG a c r d m s) (f : Crown a c d m P)
    (l : a+1≤x) (h : x<a+(m+1)) (p : P x) : clue a m (cut a c P x) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  refine ⟨m+1,.inr (.inr ⟨rfl,?_,?_⟩)⟩
  · have v := dropW g l h (by omega) p
    rw [crownW f] at v; omega
  rw [keepX (by omega),crownX f (by omega)]; omega

theorem Crown.forbidden (g : FieldG a c r d m s) (f : Crown a c d m P)
    (w : goodAt a c (clue a m) P x) (l : a-1≤x) (h : x<a+(m+1)) : x=a := by
  by_cases k : x=a-1
  · subst x; exact False.elim ((recursion.mp w.2).1 (f.cutJ g))
  by_cases t : x=a
  · exact t
  exact False.elim ((recursion.mp w.2).1 (f.cutW g (by omega) h w.1))

theorem invalidX (g : FieldG a c r d m s) (f : Crown a c d m P)
    (h : i<m) (z0 : z≤1) (v : P a ↔ z=0) (e : (i-z)%2=0) :
    clue a m (cut a c P i) := by
  have w := windCut g f h z0 v
  refine ⟨m,.inr (.inl ⟨rfl,?_,?_⟩)⟩
  · rw [w.sum (by omega),show min i m=i by omega]; exact e
  have := g.step; have := g.par
  have s0 := cutX g h (Nat.le_refl _) (f.full _ h)
  rw [crownX f (by omega)] at s0; omega

end
end EvenH
