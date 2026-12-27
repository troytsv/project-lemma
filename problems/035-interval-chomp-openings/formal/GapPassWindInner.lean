import GapPassWindPlain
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

theorem State.zero (b:7≤h) (q:Sample a c k n P R true r 1 1 0) : Loss a c off R := by
  have :=p.idx;have :=s.e;have :=s.l
  have top (j) (l:r<j) (u:j≤n) : joint a k R j=lastN:=
    State.upperGlyph s p q j l u (by omega) (by omega) (by omega)
  have base:Trace (joint a k R) .fz (h-2):=by
    refine finishZ ⟨?_,?_,?_⟩ (by omega) (by omega) ?_
    · unfold Profile.pair;rw [glyph s q (by omega) (by omega),p.high 1 (by omega) (by omega)];simp <;> omega
    · unfold dropD;rw [glyph s q (by omega) (by omega),p.high 2 (by omega) (by omega)];simp <;> omega
    · unfold behindH;rw [glyph s q (by omega) (by omega),p.high 3 (by omega) (by omega)];simp <;> omega
    intro j l u;unfold behindH;rw [glyph s q (by omega) (by omega),p.high j (by omega) (by omega)];simp <;> omega
  have mid:joint a k R h=Profile.pair:=by unfold Profile.pair;rw [glyph s q (by omega) (by omega),p.high h (by omega) (by omega)];simp <;> omega
  have below:joint a k R (h-1)=behindH:=by unfold behindH;rw [glyph s q (by omega) (by omega),p.high (h-1) (by omega) (by omega)];simp <;> omega
  have both (j) (l:h<j) (u:j≤r) (o:j%2=1) :
      (joint a k R j,joint a k R (j-1),Stage.zm)∈arrows .z ∧
      (joint a k R j,joint a k R (j-1),Stage.zm)∈arrows .zm := by
    rcases State.band s p j (by omega) (by omega) (by omega) (by omega) with g|g
    · have a1 : joint a k R j=⟨false,true,true,true⟩:=by
        rw [glyph s q (by omega) (by omega)];simp [g.1] <;> omega
      have a2 : joint a k R (j-1)=⟨false,true,true,true⟩:=by
        rw [glyph s q (by omega) (by omega)];simp [g.2] <;> omega
      rw [a1,a2];decide
    · have a1 : joint a k R j=⟨false,true,false,true⟩:=by
        rw [glyph s q (by omega) (by omega)];simp [g.1] <;> omega
      have a2 : joint a k R (j-1)=⟨false,true,false,true⟩:=by
        rw [glyph s q (by omega) (by omega)];simp [g.2] <;> omega
      rw [a1,a2];decide
  refine Sample.good s q (L:=.z) (by omega) (by omega) (by omega) (by omega) rfl (by decide)
    (growPath (r:=r) (h:=h) (L':=.zm) (by omega) (by omega) s.e (by omega) (by omega) top (by decide)
      (fun _=>climb (by rw [mid,below];decide) base (by omega)) (fun l=>(both _ l (by omega) (by omega)).1)
      (fun j d u e=>(both _ d (by omega) e).2)
      (climb (by rw [mid,below];decide) base (by omega))) (top _ (by omega) (by omega))

theorem State.left (b:7≤h) (d:2≤x) (e:x≠3) (u:x<h-1)
    (q:Sample a c k n P R false r x (h-1) 0) : Loss a c off R := by
  have :=p.idx;have :=s.e;have :=s.l
  have top (j) (l:r<j) (u:j≤n) : joint a k R j=thin:=
    State.upperGlyph s p q j l u (by omega) (by omega) (by omega)
  have base:Trace (joint a k R) .fresh (h-2):=by
    refine finishQ d e (by omega) (by omega) (by omega) ?_ ?_ ?_ ?_
    · unfold behindH;rw [glyph s q (by omega) (by omega),p.high 1 (by omega) (by omega)];simp <;> omega
    · unfold behindH;rw [glyph s q (by omega) (by omega),p.high 3 (by omega) (by omega)];simp <;> omega
    · unfold behindH;rw [glyph s q (by omega) (by omega),p.high x (by omega) (by omega)];simp <;> omega
    intro j l u g w;unfold solid;rw [glyph s q (by omega) (by omega),p.high j (by omega) (by omega)];simp <;> omega
  have mid:joint a k R h=first:=by unfold first;rw [glyph s q (by omega) (by omega),p.high h (by omega) (by omega)];simp <;> omega
  have below:joint a k R (h-1)=behindH:=by unfold behindH;rw [glyph s q (by omega) (by omega),p.high (h-1) (by omega) (by omega)];simp <;> omega
  have both (j) (l:h<j) (u:j≤r) (o:j%2=1) :
      (joint a k R j,joint a k R (j-1),Stage.qm)∈arrows .q ∧
      (joint a k R j,joint a k R (j-1),Stage.qm)∈arrows .qm := by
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
  refine Sample.good s q (L:=.q) (by omega) (by omega) (by omega) (by omega) rfl (by decide)
    (growPath (r:=r) (h:=h) (L':=.qm) (by omega) (by omega) s.e (by omega) (by omega) top (by decide)
      (fun _=>climb (by rw [mid,below];decide) base (by omega)) (fun l=>(both _ l (by omega) (by omega)).1)
      (fun j d u e=>(both _ d (by omega) e).2)
      (climb (by rw [mid,below];decide) base (by omega))) (top _ (by omega) (by omega))

#print axioms State.zero
#print axioms State.left
end Wind
end
end Screen.Coast.GapPass
