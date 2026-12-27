import GapPassWindInner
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

theorem State.right (b:7≤h) (d:5≤z) (u:z<h)
    (q:Sample a c k n P R false r 1 (r-1) z) : Loss a c off R := by
  have :=p.idx;have :=s.e;have :=s.l
  have top (j) (l:r<j) (u:j≤n) : joint a k R j=thin:=
    State.upperGlyph s p q j l u (by omega) (by omega) (by omega)
  have lo:Bottom (joint a k R):=by
    unfold Bottom;refine ⟨?_,?_,?_⟩
    · unfold behindH;rw [glyph s q (by omega) (by omega),p.high 1 (by omega) (by omega)];simp <;> omega
    · unfold solid;rw [glyph s q (by omega) (by omega),p.high 2 (by omega) (by omega)];simp <;> omega
    · unfold behindH;rw [glyph s q (by omega) (by omega),p.high 3 (by omega) (by omega)];simp <;> omega
  have mid:joint a k R h=first:=by unfold first;rw [glyph s q (by omega) (by omega),p.high h (by omega) (by omega)];simp <;> omega
  have start (a':Stage) (w:(a'=.h ∧ r=h) ∨ (a'=.hm ∧ h<r)) :
      Trace (joint a k R) a' h:=by
    by_cases l:z=h-1
    · refine climb (L':=.f) ?_ (finish lo (by omega) (by omega) ?_) (by omega)
      · rw [mid]
        rcases w with ⟨rfl,_⟩|⟨rfl,_⟩
        · have eq:joint a k R (h-1)=Profile.pair:=by unfold Profile.pair;rw [glyph s q (by omega) (by omega),p.high (h-1) (by omega) (by omega)];simp <;> omega
          rw [eq];decide
        have eq:joint a k R (h-1)=first:=by unfold first;rw [glyph s q (by omega) (by omega),p.high (h-1) (by omega) (by omega)];simp <;> omega
        rw [eq];decide
      intro j v t;unfold solid;rw [glyph s q (by omega) (by omega),p.high j (by omega) (by omega)];simp <;> omega
    refine climb (L':=.fh) ?_ (slash (i:=z) (p:=first) (by omega) (by omega) (by omega) lo
      ?_ (by decide) (by decide) ?_) (by omega)
    · rw [mid]
      rcases w with ⟨rfl,_⟩|⟨rfl,_⟩
      · have eq:joint a k R (h-1)=behindH:=by unfold behindH;rw [glyph s q (by omega) (by omega),p.high (h-1) (by omega) (by omega)];simp <;> omega
        rw [eq];decide
      have eq:joint a k R (h-1)=solid:=by unfold solid;rw [glyph s q (by omega) (by omega),p.high (h-1) (by omega) (by omega)];simp <;> omega
      rw [eq];decide
    · unfold first;rw [glyph s q (by omega) (by omega),p.high z (by omega) (by omega)];simp <;> omega
    intro j v t ne;unfold solid;rw [glyph s q (by omega) (by omega),p.high j (by omega) (by omega)];simp <;> omega
  have bottom:Trace (joint a k R) .hm h ∨ r=h:=by
    by_cases v:r=h
    · exact .inr v
    exact .inl (start _ (.inr ⟨rfl,by omega⟩))
  refine Sample.good s q (L:=.h) (by omega) (by omega) (by omega) (by omega) rfl (by decide)
    (pad (t:=r) ?_ (by omega) (by omega) ?_) (top _ (by omega) (by omega))
  · rcases bottom with v|v
    · by_cases t:r=h
      · rw [t];exact start _ (.inl ⟨rfl,t⟩)
      refine climb (L':=.hm) ?_ (pad v (by omega) (by omega) ?_) (by omega)
      · have case0 (j:Nat) (a':j=r) : (joint a k R j,joint a k R (j-1),Stage.hm)∈arrows .h:=by
          rcases State.band s p j (by omega) (by omega) (by omega) (by omega) with g|g
          · have a1 : joint a k R j=⟨true,true,true,true⟩:=by
              rw [glyph s q (by omega) (by omega)];simp [g.1];omega
            have a2 : joint a k R (j-1)=⟨false,true,true,true⟩:=by
              rw [glyph s q (by omega) (by omega)];simp [g.2];omega
            rw [a1,a2];decide
          · have a1 : joint a k R j=⟨true,true,false,true⟩:=by
              rw [glyph s q (by omega) (by omega)];simp [g.1];omega
            have a2 : joint a k R (j-1)=⟨false,true,false,true⟩:=by
              rw [glyph s q (by omega) (by omega)];simp [g.2];omega
            rw [a1,a2];decide
        exact case0 r rfl
      intro j l u e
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
    rw [v];exact start _ (.inl ⟨rfl,v⟩)
  intro j e v o;rw [top j e (by omega),top _ (by omega) (by omega)];decide

theorem State.endN (b:7≤h) (d:r=h)
    (q:Sample a c k n P R false (r-1) 1 1 4) : Loss a c off R := by
  have :=p.idx;have :=s.e;have :=s.l
  have top (j) (l:r<j) (u:j≤n) : joint a k R j=thin:=
    State.upperGlyph s p q j l u (by omega) (by omega) (by omega)
  have lo:Bottom (joint a k R):=by
    unfold Bottom;refine ⟨?_,?_,?_⟩
    · unfold behindH;rw [glyph s q (by omega) (by omega),p.high 1 (by omega) (by omega)];simp <;> omega
    · unfold solid;rw [glyph s q (by omega) (by omega),p.high 2 (by omega) (by omega)];simp <;> omega
    · unfold behindH;rw [glyph s q (by omega) (by omega),p.high 3 (by omega) (by omega)];simp <;> omega
  refine Sample.good s q (L:=.n) (by omega) (by omega) (by omega) (by omega) rfl (by decide)
    (pad (t:=r) (climb (L':=.fn) ?_ (finishN lo (by omega) (by omega) ?_ ?_) (by omega))
      (by omega) (by omega) ?_) (top _ (by omega) (by omega))
  · have m:joint a k R r=thin:=by unfold thin;rw [glyph s q (by omega) (by omega),p.high r (by omega) (by omega)];simp <;> omega
    have j:joint a k R (r-1)=solid:=by unfold solid;rw [glyph s q (by omega) (by omega),p.high (r-1) (by omega) (by omega)];simp <;> omega
    rw [m,j];decide
  · intro j l u;unfold solid;rw [glyph s q (by omega) (by omega),p.high j (by omega) (by omega)];simp <;> omega
  · unfold first;rw [glyph s q (by omega) (by omega),p.high 4 (by omega) (by omega)];simp <;> omega
  intro j e v o;rw [top j e (by omega),top _ (by omega) (by omega)];decide

#print axioms State.right
#print axioms State.endN
end Wind
end
end Screen.Coast.GapPass
