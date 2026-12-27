import GapPassBridgeOuter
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
theorem Crest.down (_l:2≤v) (u:v<b)
    (eq:∀ j, v<j → j<n → (R (3*a+j) ↔ P (3*a+j) ∧ j≠b-1)) :
    Links a n v R := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=p.idx
  refine ⟨fun t=>p.links.gap ((eq _ (by omega) (by omega)).mp t).1,?_,?_⟩
  · rw [eq _ (by omega) (by omega),eq _ (by omega) (by omega),p.links.last]
    exact and_congr_right fun _=>by omega
  intro j l r e
  rw [eq _ l (by omega),eq _ (by omega) (by omega)]
  by_cases g:b<j
  · rw [p.links.pairs _ g r e];exact and_congr_right fun _=>by omega
  by_cases h:j=b-1
  · rw [show j+1=b by omega];exact iff_of_false (fun t=>t.2 h) (fun t=>p.miss t.1)
  exact iff_of_true ⟨p.first _ (by omega),by omega⟩ ⟨p.first _ (by omega),by omega⟩

theorem Crest.last : Answer a c P (3*a+(b-1)) (4*a+k+n):=by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=p.idx
  let T:=duo a c P (3*a+(b-1)) (4*a+k+n)
  have q (z) (u:z<a) : T (3*a+z) ↔ P (3*a+z) ∧ z≠b-1:=by
    unfold T duo cut D;rw [and_assoc];exact and_congr_right fun _=>by omega
  have top (z) (l:4*a≤z) : T z ↔ 4*a<z ∧ z<4*a+(b-1):=by
    unfold T duo cut D;rw [p.top _ l];omega
  refine ⟨p.first _ (by omega),⟨(p.top _ (by omega)).mpr (by omega),by unfold D;omega⟩,?_⟩
  have f:Room a c (3*a) T:=CrestPass.kept s.toSize p.f (by omega) (by omega)
  have g:∀ i,n≤i → i<a → T (3*a+i):=fun i v u=>(q i u).mpr ⟨p.upper _ v u,by omega⟩
  have z:¬T (4*a):=by rw [top _ (by omega)];omega
  by_cases e:b=2
  · subst b
    refine Strand.bareEnd s (P:=T) ⟨f,(q 0 (by omega)).mpr ⟨p.first _ (by omega),by omega⟩,
      fun h=>p.miss h.1.1,g,?_,?_,fun t=>p.links.gap t.1.1,z⟩ ?_ ?_
    · intro j l u e;rw [q _ (by omega),q _ (by omega),p.links.pairs j (by omega) u e]
      exact and_congr_right fun _=>by omega
    · rw [q _ (by omega),q _ (by omega),p.links.last];exact and_congr_right fun _=>by omega
    · intro j h;by_cases r:j≤4*a
      · exact r
      have :=(top _ (by omega)).mp h;omega
    rw [q _ (by omega)];omega
  refine Calm.loss s (P:=T) ⟨f,fun j r=>(q _ (by omega)).mpr ⟨p.first _ (by omega),by omega⟩,
    g,z,p.down s (by omega) (by omega) (fun j _ r=>q _ (by omega)),?_,?_,
    Narrow.oddPlus (by omega) (by omega) (p.first (b-1) (by omega)) (by omega) p.odd c⟩
  · intro j t;by_cases r:j≤4*a
    · omega
    have :=(top _ (by omega)).mp t;omega
  intro j l u o;rw [top _ (by omega),top _ (by omega)];omega

#print axioms Crest.last
end Bridge
end
end Screen.Coast.GapPass
