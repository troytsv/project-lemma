import GapPassBridgeLast
namespace Screen.Coast.GapPass
open Interval Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k n m r i j t x y z : Nat} {P R : Board}
set_option maxHeartbeats 2700000
set_option maxRecDepth 5000

open CrestPass

namespace Bridge
open Pivot
variable {v b : Nat}

variable (s:Bounds a c k n) (p:Crest a c k n b P)
include s p
theorem Crest.pair (l:2≤x) (r:x<n) (q:P (3*a+x)) (w:x%2=0 ∨ b<x) :
    ∃ y v, cut a c P (3*a+x) (3*a+y) ∧
      Crest a c k n v (duo a c P (3*a+x) (3*a+y)) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=p.idx
  have z:x≠b:=fun h=>p.miss (h ▸ q)
  obtain ⟨y,g,py⟩ : ∃ y, ((x<b ∧ x%2=0 ∧ y=b-1) ∨ Link n b x y) ∧ P (3*a+y) := by
    by_cases h:x<b
    · exact ⟨b-1,.inl ⟨h,by omega,rfl⟩,p.first _ (by omega)⟩
    obtain ⟨y,t,u⟩:=p.links.mate s (by omega) (by omega) (by omega) r q
    exact ⟨y,.inr t,u⟩
  have a':2≤y ∧ y<n ∧ x≠y ∧ min x b≤y:=by unfold Link at g;omega
  let T:=duo a c P (3*a+x) (3*a+y)
  have pc:cut a c P (3*a+x) (3*a+y):=⟨py,by unfold D;omega⟩
  have low (j) (v:j<a) : T (3*a+j) ↔ P (3*a+j) ∧ j≠x ∧ j≠y:=by
    unfold T duo cut D;rw [and_assoc];exact and_congr_right fun _=>by omega
  refine ⟨y,min x b,pc,show Crest a c k n (min x b) T from
    ⟨CrestPass.kept s.toSize p.f (by omega) (by omega),by omega,
    fun j v=>(low _ (by omega)).mpr ⟨p.first _ (by omega),by omega⟩,?_,?_,
    fun j v r=>(low _ r).mpr ⟨p.upper _ v r,by omega⟩,?_,?_⟩⟩
  · by_cases h:x<b
    · rw [show min x b=x by omega];exact fun t=>t.1.2 (.inl rfl)
    rw [show min x b=b by omega];exact fun t=>p.miss t.1.1
  · rcases g with g|g
    · rw [show min x b=x by omega]
      refine p.down s (by omega) (by omega) ?_
      intro j l r;rw [low _ (by omega)]
      exact and_congr_right fun _=>by omega
    have : b<x:=g.1
    rw [show min x b=b by omega]
    exact p.links.keep s g (fun _ _ r=>low _ (by omega)) (by omega)
  · intro j v;unfold T duo cut D;rw [p.top _ v];omega
  unfold T duo;rw [←Narrow.toggle (by omega) (by omega) pc c,←Narrow.toggle (by omega) (by omega) q c]
  have :=p.odd;omega

#print axioms Crest.pair
end Bridge
end
end Screen.Coast.GapPass
