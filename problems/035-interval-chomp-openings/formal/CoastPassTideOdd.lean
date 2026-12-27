import CoastPassTide
namespace Screen.Coast
open Interval Layers Current.Wide.Arch
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
variable {a c k n i j r x y z t b v : Nat} {P Q R : Board}
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000
namespace Tide
open Narrow

variable (s:Bounds a c k n) (p:Trail a c k n i j P)
include s p

theorem Trail.slant (l : 3≤t) (w : t≤n)
    (g : t=n ∨ t<n ∧ t%2=1 ∧ (t<n-1 ∨ j=n)) :
    Answer a c P (3*a+t) (4*a+1) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=p.idx
  have z:=(p.q t (by omega)).mpr (by omega)
  let R:=duo a c P (3*a+t) (4*a+1)
  have f:Room a c (3*a) R:=CrestPass.kept s.toSize p.f (by omega) (by omega)
  have debt : even a R:=oddPlus (by omega) (by omega) z (by omega) (by rw [Trail.debt s p]) c
  have eq (b) (d:b≤a) : R (3*a+b) ↔ b≠i ∧ b≠t := by
    unfold R duo cut D;rw [p.q _ d];omega
  have up (b) (d:4*a<b) : R b ↔
      4*a+2≤b ∧ b<4*a+min i t ∨ 4*a+k+max i t<b ∧ b<5*a ∧ b≠4*a+k+j := by
    by_cases v:b<5*a+2
    · unfold R duo cut D;rw [p.top _ (by omega) v];omega
    exact iff_of_false (fun h=>by have :=p.cap _ h.1.1;have :=h.2;unfold D at this;omega) (by omega)
  have q0:=(eq 0 (by omega)).mpr (by omega)
  have q1:=(eq 1 (by omega)).mpr (by omega)
  have cap (b) (h:R b) : Narrow.segment a k n b :=by
    by_cases v:b≤4*a
    · exact .inl v
    rw [up _ (by omega)] at h;unfold Narrow.segment;omega
  have miss : ∃ i,2≤i ∧ i≤n ∧ ¬R (3*a+i):=⟨i,by omega,by omega,by rw [eq _ (by omega)];omega⟩
  have left : pop R (4*a+2) (4*a+n+1)=min i t-2 :=by
    rw [Tandem.stripCount R (by omega : 4*a+2≤4*a+2) (by omega : 4*a+2≤4*a+min i t)
      (by omega) (by intro z l u;rw [up _ (by omega)];omega)];omega
  refine ⟨z,⟨(p.top _ (by omega) (by omega)).mpr (by omega),by unfold D;omega⟩,?_⟩
  by_cases b:n≤t
  · refine xEven (P:=R) s f q0 q1 ?_ (by omega) debt ?_
    · intro z v;by_cases w:z≤4*a
      · exact .inl w
      rw [up _ (by omega)] at v;omega
    rw [pop0 (by intro z l u t;unfold CrestPass.hole at t;rw [eq _ (by omega)] at t;omega)];omega
  have right : pop R (4*a+k+1) (5*a)=n-max i t-1 :=by
    rw [Gap.add R (by omega : 4*a+k+1≤4*a+k+max i t+1) (by omega),
        pop0 (by intro z l u p;rw [up _ (by omega)] at p;omega),Nat.zero_add,
        holeCount _ (by omega : 4*a+k+max i t+1≤5*a) (by omega) (by omega : 4*a+k+max i t+1≤4*a+k+j)
          (by intro z l u;rw [up _ (by omega)];omega)]
    split <;> omega
  have sync : R (4*a) ↔ R (3*a+k+n):=by
    rw [show 4*a=3*a+a by omega,Nat.add_assoc (3*a) k n,eq _ (by omega),eq _ (by omega)];omega
  by_cases d:t<i
  · exact bothOddBound (P:=R) s f q0 q1 cap miss
      ⟨2,by omega,by omega,by omega,by rw [up _ (by omega)];omega,by intros;omega⟩
      (by omega) (by omega) debt (.inl sync)
  exact bothEven (P:=R) s f q0 q1 sync cap (by omega) (by omega) debt
    (fun z l u=>(eq _ (by omega)).mpr (by omega)) miss
#print axioms Trail.slant
end Tide
end
end Screen.Coast
