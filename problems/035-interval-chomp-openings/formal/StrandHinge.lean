import StrandPlain
import Layout
import StrandFrame

namespace Interval.Strand
noncomputable section

variable {a c x y i : Nat} {P : Board}

structure Hinged (a c i : Nat) (P : Board) : Prop where
  tiny : 1≤i ∧ i≤2
  linkIndex : P (2*a-c+2) → i=2
  shape : ∀ z, P z → z=0 ∨ z=i ∨ (3≤z ∧ z≤c) ∨ z=a-1 ∨ z=a ∨ (2*a-c+2≤z ∧ z≤2*a)
  pins : P 0 ∧ P i ∧ P (a-1) ∧ P a
  link : P (2*a-c+2) ↔ P (2*a)
  top : P c ∨ (∀ z, 2*a-c+2≤z → P z → False)
  even : pop P 3 (c+1)%2=0
  ceil : pop P (2*a-c+3) (2*a)%2=0

theorem Hinged.safe (_s : Size a c) (q : Hinged a c i P) : ¬mark a P := by
  obtain ⟨u,_,v,w⟩ := q.pins
  rintro (⟨f,_⟩|⟨_,⟨n,_⟩|⟨_,g,_⟩⟩)
  · exact f u
  · exact n v
  exact g (iff_of_true v w)

theorem Hinged.quit (s : Size a c) (q : Hinged a c i P)
    (e : x=0 ∨ x=a-1 ∨ x=a) : mark a (cut a c P x) := by
  have := s.line;have := s.bound;have := q.tiny
  obtain ⟨u,p,t,b⟩ := q.pins
  rcases e with rfl|r
  · exact quitZero s t
  refine .inr ⟨⟨u,by unfold D;omega⟩,.inr ⟨?_,?_,?_,?_⟩⟩
  · intro h
    rcases show i=1 ∨ i=2 by omega with rfl|rfl
    · have := q.shape _ (h.mp ⟨p,by unfold D;omega⟩).1;omega
    have := q.shape _ (h.mpr ⟨p,by unfold D;omega⟩).1;omega
  · intro h
    rcases r with rfl|rfl
    · exact (h.mpr ⟨b,by unfold D;omega⟩).2 (.inl rfl)
    exact (h.mp ⟨t,by unfold D;omega⟩).2 (.inl rfl)
  · intro h;have := q.shape _ h.1;omega
  intro h;have := q.shape _ h.1;omega

theorem Hinged.toPlain (s : Size a c) (q : Hinged a c i P) :
    Plain a c (duo a c P i a) := by
  have := s.line;have := s.bound;have := q.tiny
  have val : ∀ z, duo a c P i a z ↔ P z ∧
      (z=0 ∨ (3≤z ∧ z≤c) ∨ z=a-1 ∨ (2*a-c+3≤z ∧ z<2*a)) := by
    intro z;rw [duo_eq];apply and_congr_right;intro h;have := q.shape _ h
    have e : z=2*a-c+2 → i=2 := fun v => q.linkIndex (v ▸ h)
    unfold Gone D;omega
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro z p;have := ((val _).mp p).2;omega
  · rw [val,val]
    obtain ⟨p,_,h,_⟩:=q.pins;exact iff_of_true ⟨p,by omega⟩ ⟨h,by omega⟩
  · intro _
    rw [val,val];omega
  · rcases q.top with h|h
    · exact .inl ((val _).mpr ⟨h,by omega⟩)
    right;intro z l p;obtain ⟨f,g⟩ := (val z).mp p;exact h _ (by omega) f
  · rw [Rim.popAdd _ (show 1≤3 by omega) (by omega),pop0 (by
      intro w l h;rw [val];omega),Nat.zero_add]
    rw [←q.even]
    apply congrArg (fun n => n%2)
    apply popEq
    intro z l r;rw [val];exact and_iff_left (by omega)
  rw [Rim.popAdd _ (show 2*a-c+1≤2*a-c+3 by omega) (by omega),pop0 (by
    intro w l h;rw [val];omega),Nat.zero_add]
  rw [←q.ceil]
  apply congrArg (fun n => n%2)
  apply popEq
  intro z l r;rw [val];exact and_iff_left (by omega)

#print axioms Hinged.toPlain
end
end Interval.Strand
