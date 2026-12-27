import FanFifthLock
namespace Screen.DuoPass.FanFifth
open Interval Current.Wide.Arch
noncomputable section
variable {a c r m i j k u v x y : Nat} {P Q : Board}

open Coast
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
variable {t : Nat}
def mark (i : Nat) : Board:=fun z=>z=i

theorem highPair (s : Bounds a c k m) (w : MidBase a c k m 4 (mark 4) P)
    (d : Match m j t) (u:t<m-2) :
    Answer a c P (3*a+j) (3*a+(k+t)) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=d.range
  let R:=duo a c P (3*a+j) (3*a+(k+t))
  have top : R (4*a) ↔ P (4*a):=⟨fun v=>v.1.1,fun v=>⟨⟨v,by unfold D;omega⟩,by unfold D;omega⟩⟩
  have stop (z) (v:R z):z<4*a+4 := by
    apply Nat.lt_of_not_ge;intro l
    obtain ⟨x,rfl⟩:=Nat.exists_eq_add_of_le (by omega:4*a≤z)
    have :=w.b x v.1.1
    have a₁:=v.1.2;have a₂:=v.2;unfold D at a₁ a₂;omega
  refine ⟨(w.q _ (by omega)).mpr (.inl ⟨by unfold mark;omega,by omega⟩),
    ⟨(w.q _ (by omega)).mpr (.inl ⟨by unfold mark;omega,by omega⟩),by unfold D;omega⟩,
    locked (P:=R) s d u ⟨kept s.toSize w.f (by omega) (by omega),w.lo,w.hi,?_,?_,?_,?_,
      fun z v=>by have :=stop _ v;omega,?_⟩ stop⟩
  · intros;unfold struck;omega
  · intros;unfold struck;omega
  · rw [CrestPass.countThree (i:=4) (j:=j) (x:=k+t) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by intros;rfl)]
  · intro z b;rw [top];unfold R struck duo cut D;rw [w.q z b];unfold mark
    by_cases v:P (4*a) <;> simp [v] <;> omega
  rw [popEq (Q:=P)];exact w.e
  intro z l h;exact ⟨fun v=>v.1.1,fun v=>⟨⟨v,by unfold D;omega⟩,by unfold D;omega⟩⟩

theorem high (s : Bounds a c k m) (w : MidBase a c k m i (mark i) P)
    (d : i=4 ∨ i=m-3) (l:i<j) (u:j<k+m-1) : ¬goodAt a c off P (3*a+j) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  by_cases b:j=k+m-2
  · subst j
    exact ((w.pivot (j:=m) s (by omega) (by omega)
      ((w.q _ (by omega)).mpr (.inl ⟨w.none _ (by omega) (by omega),by omega⟩))
        (by intros;omega)).flip (by unfold D;omega)).reject
  by_cases c₀:i=m-3 ∨ m-3≤j ∧ j≤k+5
  · exact (w.pivot s l (by omega)
      ((w.q _ (by omega)).mpr (.inl ⟨by unfold mark;omega,by omega⟩)) (by intros;omega)).reject
  have e:i=4:=by omega
  subst i
  by_cases g:j<m-3
  · by_cases p:j%2=0
    · exact (highPair (t:=j) s w ⟨j,by omega⟩ (by omega)).reject
    exact (highPair (t:=j+1) s w ⟨j+1,by omega⟩ (by omega)).reject
  obtain ⟨t,rfl⟩:=Nat.exists_eq_add_of_le (by omega:k≤j)
  by_cases p:t%2=0
  · exact ((highPair (j:=t) s w ⟨t,by omega⟩ (by omega)).flip (by unfold D;omega)).reject
  exact ((highPair (j:=t+1) s w ⟨t+1,by omega⟩ (by omega)).flip (by unfold D;omega)).reject

#print axioms high
end
end Screen.DuoPass.FanFifth
