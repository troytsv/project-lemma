import TinyEightLockGate
namespace Interval.Eight.Locks
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 95000
variable {a g m n i j k l z x y t u v r e b s : Nat} {P Q:Board}
open Shelf Jet
variable {K N B H d w q : Nat}

theorem Fresh.hot (F:Fresh a g P) (h:¬zone a g i) :
    Shelf.trigger a g (cut a 8 P (rest a g+i)) := by
  have lo:=F.lo;have hg:=F.hg
  let Q:=cut a 8 P (rest a g+i)
  have q:digits Q 0 (g+7)=2^(g+7)-1:=by
    apply digFull
    intro j l
    exact ⟨F.fixed (by omega),by unfold D rest;omega⟩
  have e:digits Q (rest a g+(a-(4*g-4))) (2*g+1) =
       (2^(2*g+1)-1)-2^(i-(a-(4*g-4))) := by
    unfold zone hole at h
    rw [digDrop (P:=P) (i:=i-(a-(4*g-4))) (by omega) (by
      rw [Nat.add_assoc];exact F.frozen (by omega) (by omega)) (by
      intro j l
      unfold Q cut D
      apply and_congr_right;intro _
      omega)]
    rw [digFull (fun j l=>by rw [Nat.add_assoc];exact F.frozen (by omega) (by omega))]
  change Shelf.trigger a g Q
  rw [Shelf.trigger,q,separate hg (width _ _ _)]
  unfold zone hole at h
  rcases hg with rfl|rfl
  · rw [show 2*3+1=7 by rfl] at e
    rw [show (13:Nat)=6+7 from rfl,←chain (show rest a 3+(a-(4*3-4))=2*a+3-17+6 by unfold rest;omega),
      e]
    exact warm3 (width _ _ _) (by omega)
  rw [show 2*4+1=9 by rfl,show rest a 4+(a-(4*4-4))=2*a+4-17 by unfold rest;omega] at e
  rw [show (13:Nat)=9+4 from rfl,←chain (rfl:2*a+4-17+9=2*a+4-17+9),e]
  exact warm4 (width _ _ _) (by omega)

theorem long (lo:31≤a) (hg:g=3 ∨ g=4) (u:x<g+7) : x<rest a g := by unfold rest;omega

theorem localLaw (lo:31≤a) (hg:g=3∨g=4) :
    Local a 8 (Shelf.trigger a g) (field a g) (rest a g) (zone a g) (signal a g) where
  below P h := by
    have f:Fresh a g P:=⟨lo,hg,h⟩
    rw [or_iff_right (inactive lo hg (fun _ z=>f.fixed z) (fun _ b e=>f.frozen b e))]
    have r: (∃ i,i<g+7 ∧ line a g i (below a g P)) ↔ signal a g (below a g P) := by
      rcases hg with rfl|rfl
      · exact line3 lo
      exact line4 lo
    change _ ↔ signal a g (below a g P)
    rw [←r]
    constructor
    · rintro ⟨x,u,z⟩
      have q: x<g+7:=(h.1.1 x z.1).resolve_right (by omega)
      exact ⟨_,q,(f.moveAt q).mp z⟩
    rintro ⟨x,u,z⟩;exact ⟨x,long lo hg u,(f.moveAt u).mpr z⟩
  strip P h i q _:=.inl ((show Fresh a g P from ⟨lo,hg,h⟩).hot q)
#print axioms localLaw
end
end Interval.Eight.Locks
