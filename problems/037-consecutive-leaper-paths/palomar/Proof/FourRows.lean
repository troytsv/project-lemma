module

public import Proof.FinishRow
public import Proof.Reflect

@[expose] public section

namespace Thin.Plus
open Site

/-- The outside joint in layer 1 survives all later levels. To close
    the pair of colours, use the top long bar in colour 0 and a long
    bar on the last row in colour 1. -/
structure Ready (r a h : Nat) (C : Trace Site) : Prop where
  strip : Strip r a 0 (4*r+3) h C
  next : NextRail r a h C
  contact : ∃ i, C.Edge (mark i (4*r+2)) (aux 1 (3*r+2))
  upper : a=0 → Wide r C 0 0 (2*r-2)
  lower : a=1 → ∀ x, x+2≤2*r+(a+h)%2 → x%2=(a+h)%2 → Wide r C h (h-1) x

variable {r a h : Nat} {A : Trace Site}

theorem initial (hr : 3≤r) (ha : a<2) : ∃ C, Ready r a 3 C := by
  obtain ⟨A,F,N,T,J⟩ := first_rows hr
  obtain ⟨B,G,U,L⟩ := append_row hr (by decide) (by decide) F N
  have contact := U J (.inr (.inl (by omega)))
  rcases (show a=1 ∨ a=0 by omega) with rfl | rfl
  · exact ⟨B,G,L.ready,⟨1,contact⟩,by simp,fun _ => L.bars⟩
  obtain ⟨C,_,H,lift⟩ := reflected G (by decide) (b:=0) (by decide)
  refine ⟨C,H,?_,⟨2,lift contact⟩,?_,by simp⟩
  · intro s e p
    rw [show s=2*r+1 by omega]
    exact ⟨lift (U T.1 (.inl (by decide))),lift (U T.2.1 (.inl (by decide))),
      by intro t; have := (mark.inj t).2; omega⟩
  intro _
  obtain ⟨x,y,_⟩ := L.bars (2*r-2) (by omega) (by omega)
  exact ⟨lift x,lift y,by intro t; have := (mark.inj t).2; omega⟩

theorem Ready.grow (hr : 3≤r) (ha : a<2) (hh : 3≤h) (R : Ready r a h A) :
    ∃ C, Ready r a (h+1) C := by
  obtain ⟨C,F,U,L⟩ := append_row hr ha (by omega) R.strip R.next
  obtain ⟨i,x⟩ := R.contact
  refine ⟨C,F,L.ready,⟨i,U x (.inl (by omega))⟩,?_,fun _ => L.bars⟩
  intro g
  obtain ⟨j,k,e⟩ := R.upper g
  exact ⟨U j (.inl (by omega)), U k (.inl (by omega)),e⟩

theorem ready (hr : 3≤r) (ha : a<2) (hh : 3≤h) : ∃ C, Ready r a h C := by
  induction h with
  | zero => omega
  | succ h ih =>
    by_cases t : h+1=3
    · rw [t]; exact initial hr ha
    obtain ⟨A,S⟩ := ih (by omega)
    exact S.grow hr ha (by omega)

end Thin.Plus
