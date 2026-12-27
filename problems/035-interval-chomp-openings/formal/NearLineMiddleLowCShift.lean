import NearLineMiddleLowCOne
namespace NearPass.LowC
open NearPass.Band
open Interval NearRim Hall Guarded
noncomputable section
variable {a c x y z i j r m b : Nat} {t l v : Nat} {P Q : Board} {I : Mark}

set_option maxHeartbeats 1000000


def Used (a x : Nat) (P : Board) (j : Nat) := LowSet a x P j ∧ j%2=1

theorem shift (s : Size a c) (u : One a c x P)
    (l : x≤i) (r : i<a) (h : Used a x P j) (mn : ∀ z, z<j → ¬Used a x P z) :
    EvenMate a c 2 (duo a c P (a+i) (a+j)) := by
  have := s.width; have := s.offset; have := u.xeq
  obtain ⟨f,v⟩ := u.pairs
  let R := Used a x P
  have hj : R j := h
  have pred (t : Nat) (ht : j<t) :
      ∃ z, z<t ∧ R z ∧ ∀ y, z<y → y<t → ¬R y := by
    have ne : pop R 0 t≠0 := fun e => popVoid e (by omega) ht hj
    obtain ⟨z,_,p,q,g⟩ := maxPoint ne
    exact ⟨_,p,q,g⟩
  classical
  let g (t : Nat) := if m : j<t then Classical.choose (pred t m) else 0
  have pre (t : Nat) (ht : j<t) : g t<t ∧ R (g t) ∧ ∀ y, g t<y → y<t → ¬R y := by
    unfold g; rw [dite_eq_left ht]; exact Classical.choose_spec (pred t ht)
  let Q := duo a c P (a+i) (a+j)
  have good (t : Nat) (tl : 2≤t) (tr : t<c-2) (p : Q (a+t)) (e : t%2=1) :
      j<t ∧ (t<x → R t) := by
    have hi := h.1.2.1
    have ne : j≠t := fun k => p.2 (.inl (by omega))
    have m : t<x → R t := fun k => ⟨⟨by omega,k,p.1.1⟩,e⟩
    exact ⟨Nat.lt_of_not_ge (fun d => mn _ (by omega : t<j) (m (by omega))),m⟩
  have inj (t z : Nat) (tl : 2≤t) (tr : t<c-2) (p : Q (a+t)) (e : t%2=1)
      (zr : z<c-2) (w : t<z) (eq : f (g t)=f (g z)) : False := by
    have h1 := (good _ tl tr p e).1
    obtain ⟨gt,pt,_⟩ := pre t h1
    obtain ⟨_,pz,m⟩ := pre z (by omega)
    have ge : g t=g z := by
      have d := (v _ pt.1).2.1; rw [eq,(v _ pz.1).2.1] at d; exact d.symm
    have h2 : t<x := by
      by_cases k : t<x
      · exact k
      exact False.elim (by have := pz.1.2.1; omega)
    exact m t (by omega) w ((good _ tl tr p e).2 h2)
  refine ⟨fun t => f (g t),?_⟩
  dsimp only
  intro t tl tr p e
  have h1 := (good _ tl tr p e).1
  obtain ⟨gt,pt,_⟩ := pre t h1
  obtain ⟨⟨a1,a2,a3⟩,_,b1,b2⟩ := v _ pt.1
  have := pt.2; have := h.2
  refine ⟨by omega,by omega,by omega,
    (duoSame (by omega) (by omega) (by omega) (by omega)).mpr a3,?_⟩
  intro z zl zr q w eq
  by_cases b : t<z
  · exact False.elim (inj t z tl tr p e zr b eq)
  by_cases d : z<t
  · exact False.elim (inj z t zl zr q w tr d eq.symm)
  omega

end
end NearPass.LowC
