import GapPassWindGlyph
namespace Screen.Coast.GapPass
open Interval Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k n m r i j t x y z : Nat} {P R : Board}
set_option maxHeartbeats 2600000
set_option maxRecDepth 5000

open CrestPass

open DuoPass.FifthHigh
namespace Wind
variable {h v b d : Nat}

variable {u:Nat} {g:Bool}
variable (s:Bounds a c k n) (p:State a c k n h r P)
include s p

theorem State.plain (q:Sample a c k n P R false r 1 1 0) : Loss a c off R := by
  have :=p.idx;have :=s.e;have :=s.l
  have top (j) (l:r<j) (u:j≤n) : joint a k R j=thin:=
    State.upperGlyph s p q j l u (by omega) (by omega) (by omega)
  by_cases w:h≤3
  · have tiny:=p.tiny w
    refine Sample.good s q (L:=.small) (by omega) (by omega) (by omega) (by omega) rfl
      (by decide) (small (by omega) (by omega) ?_ ?_) (top _ (by omega) (by omega))
    · have eq (j) (v:1≤j) (u:j≤3) : P (3*a+k+j) ↔ j≠h:=by
        by_cases b:j≤h
        · rw [p.high j v b];omega
        exact iff_of_true (tiny.2 _ (by omega) (by omega)) (by omega)
      rcases (show h=1 ∨ h=2 ∨ h=3 by omega) with rfl|rfl|rfl
      · right;right; refine ⟨?_,?_,?_⟩ <;> simp [solid,behindH,Profile.pair] <;> rw [glyph s q (by omega) (by omega),eq _ (by omega) (by omega)] <;> simp <;> omega
      · right;left; refine ⟨?_,?_,?_⟩ <;> simp [first,behindH] <;> rw [glyph s q (by omega) (by omega),eq _ (by omega) (by omega)] <;> simp <;> omega
      · left; refine ⟨?_,?_,?_⟩ <;> simp [solid,behindH,Profile.pair] <;> rw [glyph s q (by omega) (by omega),eq _ (by omega) (by omega)] <;> simp <;> omega
    intro j b v; unfold solid;rw [glyph s q (by omega) (by omega)];simp [tiny.2 j (by omega) (by omega)];omega
  have lo:Bottom (joint a k R):=by
    unfold Bottom;refine ⟨?_,?_,?_⟩
    · unfold behindH;rw [glyph s q (by omega) (by omega),p.high 1 (by omega) (by omega)];simp <;> omega
    · unfold solid;rw [glyph s q (by omega) (by omega),p.high 2 (by omega) (by omega)];simp <;> omega
    · unfold behindH;rw [glyph s q (by omega) (by omega),p.high 3 (by omega) (by omega)];simp <;> omega
  have base:=finish lo (by omega : 3≤h-2) (by omega) (by intro j l u;unfold solid;rw [glyph s q (by omega) (by omega),p.high j (by omega) (by omega)];simp <;> omega)
  have mid:joint a k R h=first:=by unfold first;rw [glyph s q (by omega) (by omega),p.high h (by omega) (by omega)];simp <;> omega
  have below:joint a k R (h-1)=solid:=by unfold solid;rw [glyph s q (by omega) (by omega),p.high (h-1) (by omega) (by omega)];simp <;> omega
  have both (j) (l:h<j) (u:j≤r) (o:j%2=1) :
      (joint a k R j,joint a k R (j-1),Stage.bm)∈arrows .b ∧
      (joint a k R j,joint a k R (j-1),Stage.bm)∈arrows .bm := by
    rcases State.band s p j (by omega) (by omega) (by omega) (by omega) with g|g
    · have a1 : joint a k R j=⟨true,true,true,true⟩:=by
        rw [glyph s q (by omega) (by omega)];simp [g.1];omega
      have a2 : joint a k R (j-1)=⟨true,true,true,true⟩:=by
        rw [glyph s q (by omega) (by omega)];simp [g.2];omega
      rw [a1,a2];decide
    · have a1 : joint a k R j=⟨true,true,false,true⟩:=by
        rw [glyph s q (by omega) (by omega)];simp [g.1];omega
      have a2 : joint a k R (j-1)=⟨true,true,false,true⟩:=by
        rw [glyph s q (by omega) (by omega)];simp [g.2];omega
      rw [a1,a2];decide
  refine Sample.good s q (L:=.b) (by omega) (by omega) (by omega) (by omega) rfl (by decide)
    (growPath (r:=r) (h:=h) (L':=.bm) (by omega) (by omega) s.e (by omega) (by omega) top (by decide)
      (fun _=>climb (by rw [mid,below];decide) base (by omega)) (fun l=>(both _ l (by omega) (by omega)).1)
      (fun j d u e=>(both _ d (by omega) e).2)
      (climb (by rw [mid,below];decide) base (by omega))) (top _ (by omega) (by omega))
#print axioms State.plain
end Wind
end
end Screen.Coast.GapPass
