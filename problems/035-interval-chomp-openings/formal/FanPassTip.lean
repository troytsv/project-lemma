import FanPassOddLoss
namespace Rim.Fans
open Interval
noncomputable section
variable {a c i x y z u v : Nat} {P Q : Board}
theorem tip (s : Size a c) (g : Legal a c P) (t : P (a-1))
    (l : 2≤i) (k : i<c-2) (e : i%2=0) (m : miss a c i P) (r : rows a c i P)
    (b : ∀ j, j<i → P (a+j)) (j : ∀ u, u<i → P (2*a+u)) (f : far a c i P%2=1) :
    Win a c P := by
  have := s.width;have := s.offset
  obtain ⟨v,w⟩ := farEnd s f
  have lv := w.1;have uv := w.2.1
  by_cases ev : v%2=0
  · let x := a+(i-1)
    have q : P x := b _ (by omega)
    have keep (u) (d : u<i-1) : cut a c P x (a+u) :=
      survives (b u (by omega)) (by unfold x;omega) (by unfold x;omega)
    have keepC (u) (d : u<i-1) : cut a c P x (2*a+u) :=
      survives (j u (by omega)) (by unfold x;omega) (by unfold x;omega)
    apply Play.pick q
    refine evenLoss s (step g _) (i:=i) (v:=v)
      ⟨⟨l,k,e⟩,survives t (by unfold x;omega) (by unfold x;omega),missLate m (by unfold x;omega),
      keep 0 (by omega),keepC 0 (by omega),fun _ p => r _ p.1,?_,?_,
      ⟨gone _ _ _ _,fun p => p.2 (by unfold x D;omega)⟩,?_,
      w.keep (survives w.2.2.1 (by unfold x;omega) (by unfold x;omega)),ev⟩
    · rintro y _ ⟨d,rfl,h,_⟩
      rw [show y=a+(y-a) by omega, Nat.add_assoc]
      exact iff_of_true (keep _ (by omega)) (keep _ (by omega))
    · rintro y _ ⟨d,rfl,h,_⟩
      rw [show y=2*a+(y-2*a) by omega,Nat.add_assoc]
      exact iff_of_true (keepC _ (by omega)) (keepC _ (by omega))
    unfold far;rw [cPop (by unfold x;omega) (by unfold x;omega)]
    exact f
  let x := if i=2 then v else 2
  have xv : (i=2 ∧ x=v) ∨ (2<i ∧ x=2) := by unfold x;split <;> omega
  have q := (m x (by omega)).mpr (by omega)
  have n := grMiss s (by omega) m;have nn := grDrop (a:=a) (c:=c) q (by omega)
  have both (z) (p : P z) (u : z=2*a ∨ z=2*a+1) : cut a c P x z :=
    ⟨p,by unfold D;omega⟩
  have wp : cut a c P x (2*a+1-c+v) := ⟨w.2.2.1,by unfold D;omega⟩
  have top : last a c 2 (cut a c P x) v := ⟨by omega,(w.keep wp).2⟩
  refine Play.pick q (oddLoss s (step g _) (v:=v)
    ⟨survives t (by omega) (by omega),
      survives ((m _ (by omega)).mpr (by omega)) (by omega) (by omega),
      survives ((m _ (by omega)).mpr (by omega)) (by omega) (by omega),?_,
      survives (b 0 (by omega)) (by omega) (by omega),
      survives (b 1 (by omega)) (by omega) (by omega),?_,?_,top,by omega⟩
    (.inl ⟨by omega,iff_of_true (both _ (j 0 (by omega)) (.inl rfl))
      (both _ (j 1 (by omega)) (.inr rfl))⟩))
  · intro p;have := (m _ (by omega)).mp p.1;have := p.2;unfold D at this;omega
  · rintro y ⟨p,d⟩;have := r _ p;unfold D at d;omega
  unfold far
  by_cases low : i=2
  · rw [popSingle (x:=2*a+1-c+v) (by omega) (by omega) wp (by
      intro y b h p
      have d := p.2;unfold D at d
      by_cases eq : y=2*a+1-c+v
      · exact eq
      exact False.elim (top.2.2.2 (y-(2*a+1-c)) (by omega) (by omega)
        (by rw [Nat.add_sub_of_le (by omega)];exact p)))]
  rw [popAdd _ (j:=2*a+1-c+i) (by omega) (by omega),
      pop0 (r:=2*a+1-c+i) (by intro y _ _ p;have := r _ p.1;omega),Nat.zero_add,
      popEq (Q:=P) (by intro y _ _;exact ⟨fun p => p.1,fun p => ⟨p,by unfold D;omega⟩⟩)]
  exact f
#print axioms tip
end
end Rim.Fans
