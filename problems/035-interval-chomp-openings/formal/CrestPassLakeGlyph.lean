import CrestPassLakeRead
namespace Screen.DuoPass.FifthHigh
open Interval Layers Current.Wide.Arch
noncomputable section
variable {a c r m i b j x y k u v : Nat} {P : Board}
set_option maxHeartbeats 1500000
open Current.Wide.Arch.CrestPass
open Screen.Coast

open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
open Current Current.Wide.Crest Current.Wide.Arch.CrestWord
set_option maxRecDepth 5000
namespace Lake
variable {h n t j : Nat}


variable {f : Nat → Joint} {w z : Tag} {p q y g : Joint}
structure Glyph (v : Joint) (p q h u : Prop) : Prop where
  pq : v.q=true ↔ p
  pd : v.d=true ↔ q
  ph : v.h=true ↔ h
  pu : v.u=true ↔ u

theorem Glyph.out {α β γ δ : Prop} (e : Glyph p α β γ δ)
    (ep : (q.q=true ↔ α) ∧ (q.d=true ↔ β) ∧ (q.h=true ↔ γ) ∧ (q.u=true ↔ δ)) :
    p=q := by
  have pe:=Bool.eq_iff_iff.mpr (e.pq.trans ep.1.symm)
  have de:=Bool.eq_iff_iff.mpr (e.pd.trans ep.2.1.symm)
  have he:=Bool.eq_iff_iff.mpr (e.ph.trans ep.2.2.1.symm)
  have ue:=Bool.eq_iff_iff.mpr (e.pu.trans ep.2.2.2.symm)
  cases p;cases q;rw [Joint.mk.injEq];exact ⟨pe,de,he,ue⟩

theorem close (e : (p,q,y,g) ∈ final w) (h₄ : f 4=p) (h₃ : f 3=q) (h₂ : f 2=y)
    (h₁ : f 1=g) : Good f w 4 :=
  .tail (by rwa [h₁,h₂,h₃,h₄])

theorem push (e : (z,p,q) ∈ arrows w) (l : 4≤n-2)
    (b : f n=p) (c : f (n-1)=q) (d : Good f z (n-2)) : Good f w n := by
  rw [show n=n-2+2 by omega]
  exact .grow l (by rwa [show n-2+2=n by omega,show n-2+1=n-1 by omega,b,c]) d

theorem bottom_flat (l : 4≤n) (e : n%2=0)
    (a : ∀ j, 1≤j → j≤n → Glyph (f j) (j≠1 ∧ j≠3) True True True) :
    Good f .flat n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases b : n=4
    · subst n
      refine close (p:=solid) (q:=behindH) (y:=solid) (g:=behindH) (by decide +kernel) ?_ ?_ ?_ ?_
      · exact (a _ (by omega) (by omega)).out (by simp [solid] <;> omega)
      · exact (a _ (by omega) (by omega)).out (by simp [behindH] <;> omega)
      · exact (a _ (by omega) (by omega)).out (by simp [solid] <;> omega)
      · exact (a _ (by omega) (by omega)).out (by simp [behindH] <;> omega)
    refine push (z:=.flat) (p:=solid) (q:=solid) (by decide +kernel) (by omega) ?_ ?_ ?_
    · exact (a _ (by omega) (by omega)).out (by simp [solid] <;> omega)
    · exact (a _ (by omega) (by omega)).out (by simp [solid] <;> omega)
    exact ih _ (by omega) (by omega) (by omega) (fun j l u=>a _ l (by omega))

theorem bottom_dend (l : 4≤n) (e : n%2=0)
    (a : ∀ j, 1≤j → j≤n → Glyph (f j) (j≠1 ∧ j≠3) True False True) :
    Good f .dend n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases b : n=4
    · subst n
      refine close (p:=Profile.first) (q:=Profile.pair) (y:=Profile.first) (g:=Profile.pair) (by decide +kernel) ?_ ?_ ?_ ?_
      · exact (a _ (by omega) (by omega)).out (by simp [Profile.first] <;> omega)
      · exact (a _ (by omega) (by omega)).out (by simp [Profile.pair] <;> omega)
      · exact (a _ (by omega) (by omega)).out (by simp [Profile.first] <;> omega)
      · exact (a _ (by omega) (by omega)).out (by simp [Profile.pair] <;> omega)
    refine push (z:=.dend) (p:=Profile.first) (q:=Profile.first) (by decide +kernel) (by omega) ?_ ?_ ?_
    · exact (a _ (by omega) (by omega)).out (by simp [Profile.first] <;> omega)
    · exact (a _ (by omega) (by omega)).out (by simp [Profile.first] <;> omega)
    exact ih _ (by omega) (by omega) (by omega) (fun j l u=>a _ l (by omega))

theorem bottom_nend (l : 4≤n) (e : n%2=0)
    (a : ∀ j, 1≤j → j≤n → Glyph (f j) (j≠1 ∧ j≠3) True False True) :
    Good f .nend n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases b : n=4
    · subst n
      refine close (p:=Profile.first) (q:=Profile.pair) (y:=Profile.first) (g:=Profile.pair) (by decide +kernel) ?_ ?_ ?_ ?_
      · exact (a _ (by omega) (by omega)).out (by simp [Profile.first] <;> omega)
      · exact (a _ (by omega) (by omega)).out (by simp [Profile.pair] <;> omega)
      · exact (a _ (by omega) (by omega)).out (by simp [Profile.first] <;> omega)
      · exact (a _ (by omega) (by omega)).out (by simp [Profile.pair] <;> omega)
    refine push (z:=.nend) (p:=Profile.first) (q:=Profile.first) (by decide +kernel) (by omega) ?_ ?_ ?_
    · exact (a _ (by omega) (by omega)).out (by simp [Profile.first] <;> omega)
    · exact (a _ (by omega) (by omega)).out (by simp [Profile.first] <;> omega)
    exact ih _ (by omega) (by omega) (by omega) (fun j l u=>a _ l (by omega))

end Lake

end
end Screen.DuoPass.FifthHigh
