import GapPassBridge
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

theorem Calm.outer (s:Bounds a c k n) (p:Calm a c k n P) (l:3*a+n≤x) (u:x<4*a)
    (h:P x) : ¬Loss a c off (Interval.cut a c P x) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  obtain ⟨y,r,w,d,t⟩ : ∃ y,3*a+n≤y ∧ y<4*a ∧ x≠y ∧ (x=3*a+k+n ∨ y=3*a+k+n) := by
    by_cases g:x=3*a+k+n
    · exact ⟨3*a+n,by omega⟩
    exact ⟨3*a+k+n,by omega⟩
  have py:P y:=by
    obtain ⟨z,rfl⟩:=Nat.exists_eq_add_of_le (by omega:3*a≤y)
    exact p.upper _ (by omega) (by omega)
  let T:=duo a c P x y
  have lo (z) (a':z≤4*a): T z ↔ P z ∧ z≠x ∧ z≠y:=by
    unfold T duo Interval.cut D;rw [and_assoc];exact and_congr_right fun _=>by omega
  have high (z) (l':4*a<z) (g:z≤4*a+n) : T z ↔ P z:=by
    by_cases e:z=4*a+n
    · have v:¬P z := fun h=>by have :=p.top _ h;omega
      exact iff_of_false (fun p=>v p.1.1) v
    unfold T duo Interval.cut;rw [and_iff_left (by unfold D;omega),and_iff_left (by unfold D;omega)]
  intro m
  apply (Interval.recursion.mp m).2
  refine ⟨y,⟨py,by unfold D;omega⟩,Narrow.xMatch s (P:=T)
    (CrestPass.kept s.toSize p.f (by omega) (by omega))
    ((lo _ (by omega)).mpr ⟨p.first 0 (by omega),by omega⟩)
    ((lo _ (by omega)).mpr ⟨p.first 1 (by omega),by omega⟩) ?_ ?_ ?_
    (Narrow.two (by omega) (by omega) (by omega) (by omega) h py d p.d c) ?_⟩
  · refine iff_of_false (fun h=>p.cut h.1.1) ?_
    intro h;have g:=(lo _ (by omega:3*a+k+n≤4*a)).mp h;omega
  · intro z q;have :=p.top _ q.1.1;omega
  · rw [popEq (Q:=P) (fun z h g=>high z h (by omega))]
    exact Strand.twinned_even s p.xp
  apply maxTwo (i:=x-3*a) (j:=y-3*a)
  intro j l u g;unfold CrestPass.hole at g
  rw [lo _ (by omega),and_iff_right (p.upper _ (by omega) (by omega))] at g;omega

theorem Calm.lower (s:Bounds a c k n) (p:Calm a c k n P) :
    Answer a c P (3*a+1) (3*a+2) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  let T:=duo a c P (3*a+1) (3*a+2)
  have lo (z) (l:3≤z) (u:z<a) : T (3*a+z) ↔ P (3*a+z) := by
    unfold T duo Interval.cut;rw [and_iff_left (by unfold D;omega),and_iff_left (by unfold D;omega)]
  refine ⟨p.first _ (by omega),⟨p.first _ (by omega),by unfold D;omega⟩,
    Strand.bareEnd s (P:=T)
    ⟨CrestPass.kept s.toSize p.f (by omega) (by omega),
    ⟨⟨p.first 0 (by omega),by unfold D;omega⟩,by unfold D;omega⟩,
    fun g=>g.2 (.inl rfl),fun z l u=>(lo z (by omega) u).mpr (p.upper z l u),
    ?_,?_,fun g=>p.links.gap g.1.1,fun g=>p.cut g.1.1⟩ ?_ (fun g=>g.1.2 (.inl rfl))⟩
  · intro j l r e;rw [lo _ l (by omega),lo _ (by omega) (by omega)]
    exact p.links.pairs _ (by omega) r e
  · rw [lo _ (by omega) (by omega),lo _ (by omega) (by omega)]
    exact p.links.last
  intro z q;have :=p.top _ q.1.1;have w:=q.1.2;unfold D at w;omega

#print axioms Calm.outer
#print axioms Calm.lower
end Bridge
end
end Screen.Coast.GapPass
