import GapPassStitchHigh
namespace Screen.Coast.GapPass
open Interval Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k n m r i j t x y z : Nat} {P R : Board}
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

open CrestPass

namespace Pivot
variable {v b : Nat}

variable (s:Bounds a c k n) (p:Edge a c k n v b P)
include s p
theorem Edge.pair (l:2≤x) (r:x<n-1) (q:P (3*a+x)) :
    ∃ y w, cut a c P (3*a+x) (3*a+y) ∧
     Edge a c k n v w (duo a c P (3*a+x) (3*a+y)) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=p.idx
  have xv:x≠v:=fun h=>p.st.1 (h ▸ q)
  have xb:x≠b:=fun h=>p.miss (h ▸ q)
  obtain ⟨j,g,d⟩ : ∃ j, (2≤j ∧ j+1<n-1) ∧
      (j<v ∧ j%2=0 ∨ v<j ∧ j%2=1) ∧ (x=j ∨ x=j+1) := by
    by_cases h:x%2=1 <;> by_cases z:x<v
    · exact ⟨x-1,by omega⟩
    · exact ⟨x,by omega⟩
    · exact ⟨x,by omega⟩
    exact ⟨x-1,by omega⟩
  have pair:P (3*a+j) ↔ P (3*a+(j+1)):=by
    rcases d.1 with h|h
    · exact p.st.2.1 j (by omega) h.1 h.2
    exact p.st.2.2 j h.1 (by omega) h.2
  have good:P (3*a+j) ∧ P (3*a+(j+1)):=by
    rcases d.2 with rfl|rfl
    · exact ⟨q,pair.mp q⟩
    exact ⟨pair.mpr q,q⟩
  obtain ⟨y,kp,py⟩:∃ y, ((x=j ∧ y=j+1) ∨ (x=j+1 ∧ y=j)) ∧ P (3*a+y) := by
    rcases d.2 with h|h
    · exact ⟨_,.inl ⟨h,rfl⟩,good.2⟩
    exact ⟨_,.inr ⟨h,rfl⟩,good.1⟩
  let T:=duo a c P (3*a+x) (3*a+y)
  have pc:cut a c P (3*a+x) (3*a+y):=⟨py,by unfold D;omega⟩
  have lo (z) (u:z<a) : T (3*a+z) ↔ P (3*a+z) ∧ z≠j ∧ z≠j+1:=by
    unfold T duo cut D;rw [and_assoc];exact and_congr_right fun _=>by omega
  have ne:j≠b:=fun h=>p.miss (h ▸ good.1)
  refine ⟨y,min b j,pc,show Edge a c k n v (min b j) T from
    ⟨CrestPass.kept s.toSize p.f (by omega) (by omega),by omega,⟨fun h=>p.st.1 h.1.1,?_,?_⟩,
      fun z v=>(lo z (by omega)).mpr ⟨p.first z (by omega),by omega⟩,?_,fun h=>p.gap h.1.1,
      fun z l u=>(lo z u).mpr ⟨p.upper z l u,by omega⟩,?_,?_⟩⟩
  · intro z w u e
    rw [lo _ (by omega),lo _ (by omega),p.st.2.1 z w u e]
    exact and_congr_right fun _=>by omega
  · intro z w u e
    rw [lo _ (by omega),lo _ (by omega),p.st.2.2 z w u e]
    exact and_congr_right fun _=>by omega
  · by_cases h:b≤j
    · rw [show min b j=b by omega];exact fun h=>p.miss h.1.1
    rw [show min b j=j by omega,lo _ (by omega)];exact fun h=>h.2.1 rfl
  · intro z v;unfold T duo cut D;rw [p.top _ v];omega
  unfold T duo;rw [←Narrow.toggle (by omega) (by omega) pc c,←Narrow.toggle (by omega) (by omega) q c]
  have :=p.odd;omega

#print axioms Edge.pair
end Pivot
end
end Screen.Coast.GapPass
