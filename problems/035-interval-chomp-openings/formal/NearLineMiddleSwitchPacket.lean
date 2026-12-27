import NearLineMiddleSwitchCase
namespace NearPass.Switch
open Interval NearRim Hall Band
noncomputable section
variable {a c i j t b l m r x y z d w v h q : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

theorem Case.second (s : Size a c) (u : Case a c q v x P) (f : Frame a c Q)
    (b : ∀ z,z<3*a → (Q z ↔ P z))
    (r : ∀ z,3*a≤z → (Q z ↔ 3*a+q+1≤z ∧ z<3*a+v-1)) :
    Anchor.Spine.Second a c v v Q := by
  have := s.width;have := s.offset;have := s.even;have := s.odd
  have := u.pos;have := u.odd;have := u.beginAt;have := u.top;have := u.even
  have ke : k a c=a+1-c := rfl
  have :=u.lower;have :=u.upper
  have low (z : Nat) (l : a≤z) (d : z<a+(c-2)) : Q z ↔ z≠a+v := by
    rw [b _ (by omega),u.row _ l (by omega)];omega
  have high (z : Nat) (l : 2*a≤z) (d : z<3*a) := (b z d).trans (u.line z l d)
  have first : ¬Q (a+v):=fun p=>(low _ (by omega) (by omega)).mp p rfl
  refine ⟨f,by omega,by omega,by omega,u.even,u.even,.inr ⟨x-a,c-1+q,by omega,by omega,by omega,?_⟩,
    fun i l=>(low _ (by omega) (by omega)).mpr (by omega),?_,?_,?_,?_,first,first,?_,
    ⟨(low _ (by omega) (by omega)).mpr (by omega),(low _ (by omega) (by omega)).mpr (by omega)⟩,
    ?_,?_,?_⟩
  · intro i l d;rw [b _ (by omega),u.row _ (by omega) (by omega)];omega
  · intro i l;rw [high _ (by omega) (by omega)];omega
  · intro i l p;have := (high _ (by omega) (by omega)).mp p;omega
  · unfold Anchor.far;rw [pop0 (by intro z l d;rw [high _ (by omega) d];omega)]
  · intro z p;by_cases h : z<3*a
    · omega
    have := (r _ (by omega)).mp p;omega
  · intro z l d m;rw [low _ (by omega) (by omega),low _ (by omega) (by omega)];omega
  · intro z l d m;rw [low _ (by omega) (by omega),low _ (by omega) (by omega)];omega
  · intro z l d m;rw [r _ l,r _ (by omega)];omega
  intro _;rw [r _ (by omega),r _ (by omega)];omega

def substitute (a v : Nat) (P : Board) : Board:=fun z=>(P z ∧ z<3*a) ∨ z=3*a+(v-2)

theorem Case.replace (s : Size a c) (u : Case a c q v x P) (w : v=q+3) :
    Anchor.Spine.Second a c v v (substitute a v P) := by
  have := s.width;have := s.offset;have := s.even;have := s.odd
  have := u.pos;have := u.odd;have := u.beginAt;have := u.top;have := u.even
  have ke : k a c=a+1-c := rfl
  have :=u.lower;have :=u.upper
  refine u.second s ?_ (fun z l=>by unfold substitute;rw [or_iff_left (by omega),and_iff_left l]) (fun z l=>by unfold substitute;omega)
  refine ⟨⟨?_,by intro x l;omega,?_⟩,fun z l p=>.inl ⟨u.base _ l p,by omega⟩⟩
  · rintro z (⟨p,_⟩|rfl)
    · exact u.field.1 _ p
    unfold first hole;omega
  intro z p y d t
  rcases p with ⟨h,l⟩|rfl
  · exact .inl ⟨u.field.2.2 _ h _ d t,by unfold D at *;omega⟩
  by_cases b : y<a
  · exact .inl ⟨u.base _ b d,by omega⟩
  by_cases h : y<2*a
  · exact .inl ⟨(u.row _ (by omega) h).mpr (by unfold D at t;omega),by omega⟩
  by_cases j : y<3*a
  · exact .inl ⟨(u.line _ (by omega) j).mpr (by unfold D at t;omega),j⟩
  exact .inr (by unfold D at t;omega)

#print axioms Case.replace
end
end NearPass.Switch
