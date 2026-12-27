import DuoPassNestLoss
namespace Screen.DuoPass.Film
open Interval Current.Wide.Arch Current.Wide.Arch.CrestPass
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k m d l n i j x y t b r z u v : Nat} {P Q W : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 2400000
open Screen.Coast Layers

open Middle

open FifthHigh Narrow

namespace Nest

namespace Wave
variable (s:Bounds a c k m) (h:Wave a c k m i P)
include s h


theorem foundry (l:4≤j) (e:j%2=0)
    (w: ((j<i ∧ b=j ∨ j=i ∧ j+1<b ∧ b≤k+j+1) ∧
      ys a k (duo a c P (3*a+(j+1)) (3*a+b))%2=0) ∨
      ((j=i ∧ ∃ r, b=k+r ∧ i+4≤r ∧ r≤m ∧ r%2=0) ∧
      ys a k (duo a c P (3*a+(j+1)) (3*a+b))%2=1)) :
    Answer a c P (3*a+(j+1)) (3*a+b) := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l;have :=h.iu;have :=h.il;have :=h.ie
  have r : j≤i ∧ j≤b ∧ b≠j+1 ∧ b<a ∧ (j=i ∨ b=j) := by
    rcases w with ⟨g,_⟩|⟨⟨_,r,_,_⟩,_⟩ <;> omega
  let R:=duo a c P (3*a+(j+1)) (3*a+b)
  have q := h.f.haveAt (3*a+(j+1)) (by omega) (by omega)
  have p : cut a c P (3*a+(j+1)) (3*a+b):=⟨h.f.haveAt _ (by omega) (by omega),by unfold D;omega⟩
  have f:Room a c (3*a) P:=⟨h.f.toReady,fun z l u=>h.f.haveAt _ l (by omega)⟩
  have d:hs a P=1:=by
    refine popSingle (x:=a) (by omega) (by omega) (by rw [CrestPass.hole,show 3*a+a=4*a by omega];exact h.a0) ?_
    intro z l u v;apply Classical.byContradiction;intro b
    exact v (h.f.haveAt _ (by omega) (by omega))
  have bits (z) (u:z<a) : R (3*a+z) ↔ z≠j+1 ∧ z≠b := by
    unfold R;rw [duo_eq,and_iff_right (h.f.haveAt _ (by omega) (by omega))];unfold Gone D;omega
  have head (z) (l:4*a<z) (u:z<4*a+j) : R z :=
    ⟨⟨h.head _ l (by omega),by unfold D;omega⟩,by unfold D;omega⟩
  refine ⟨q,p,Loom.loss s (P:=R) (i:=j)
    ⟨kept s.toSize f (by omega) (by omega),l,by omega,e,(bits 0 (by omega)).mpr (by omega),
      (bits 1 (by omega)).mpr (by omega),fun t=>(bits (j+1) (by omega) |>.mp t).1 rfl,
      head _ (by omega) (by omega),?_,?_,?_,?_,?_⟩⟩
  · intro z v;have :=v.1.2;have :=v.2;have :=h.cap z v.1.1
    have aa:z≠4*a:=fun w=>h.a0 (w ▸ v.1.1)
    have ab:z≠4*a+i:=fun w=>h.miss (w ▸ v.1.1)
    unfold D at *;omega
  · unfold R duo hs
    rw [←toggle (by omega) (by omega) p c,←toggle (by omega) (by omega) q c];unfold hs at d;omega
  · intro z l u g
    exact iff_of_true (head _ (by omega) (by omega)) (head _ (by omega) (by omega))
  · intro z l u g
    rw [Nat.add_assoc (3*a) z 1,bits z (by omega),bits (z+1) (by omega)];omega
  rcases w with ⟨lo,m⟩|⟨⟨eq,r,t,lo,hi,e⟩,p⟩
  · exact .inl ⟨m,b,by omega,by omega,by omega,by omega,fun _ _ u=>bits _ u⟩
  refine .inr ⟨p,?_⟩
  by_cases d:r=m
  · exact .inl (fun z=>by have :=(bits (k+m) (by omega)).mp z;omega)
  exact .inr ⟨r,by omega,by omega,e,fun _ _ u=>by rw [bits _ u,t]⟩
end Wave
theorem rule (s:Bounds a c k m) : Rule a c k m :=
  fun h l e d v=>h.foundry s l e (.inl ⟨d,v⟩)
#print axioms rule
end Nest
end
end Screen.DuoPass.Film
