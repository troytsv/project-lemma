import FanFifthJoin
namespace Screen.DuoPass.FanFifth
open Interval Layers Current.Wide.Arch
noncomputable section
variable {a c r m i j k u v x y : Nat} {P Q : Board}

open Coast
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

theorem Split.flip (s : Bounds a c k m) (p : Split a c k m i P) :
    Answer a c P (4*a) (3*a+1) := by
  have := s.sum;have :=s.offset;have := s.l;have :=s.w;have :=p.d
  have one:= (p.q 1 (by omega)).mpr (by omega)
  refine ⟨p.top,⟨one,by unfold D;omega⟩,?_⟩
  let T : Board := fun z=>z≤4*a ∧ z≠3*a+1 ∧ z≠3*a+i ∧ Physical.Board a c z
  let W : Board := fun z=>4*a+k+i+1≤z ∧ z<4*a+k+m ∧ P z
  have enter (z) (d:2*a≤z) : Physical.Board a c z := by
    rw [show z=2*a+(z-2*a) by omega]; exact fullAfter s.region (by omega) _
  have f : Room a c (3*a) T := by
    refine frontRoom s.region (by omega) ⟨fun _ h=>h.2.2.2,fun _ l h=>⟨by omega,by omega,by omega,h⟩,?_⟩
    intro y q x b d
    unfold T at q ⊢;unfold D at d
    exact ⟨by omega,by omega,by omega,b⟩
  have t : Y.Core a c m i T := by
    refine ⟨f,by omega,by omega,?_,⟨by omega,by omega,by omega,enter _ (by omega)⟩,fun _ h=>h.1⟩
    intro j l;unfold T;simp only [enter _ (by omega:2*a≤3*a+j),and_true];omega
  have eq : duo a c P (4*a) (3*a+1)=augment (shut a c k m T) W := by
    funext z;apply propext
    by_cases v : z<3*a
    · have d:P z↔Physical.Board a c z := ⟨p.f.ok.1 z,CoastPass.lowFull s.toSize p.f z v⟩
      unfold augment shut duo cut W T D;rw [d];by_cases u:Physical.Board a c z <;> simp [u] <;> omega
    by_cases b : z<4*a
    · obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le (by omega:3*a≤z)
      unfold augment shut duo cut W T D;rw [p.q _ (by omega)]
      simp only [enter _ (by omega:2*a≤3*a+j),and_true];omega
    obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le (by omega:4*a≤z)
    have h:=p.stop j
    unfold augment shut duo cut W T D
    simp only [enter _ (by omega:2*a≤4*a+j),and_true]
    by_cases v:P (4*a+j)
    · have := h v; simp [v];omega
    simp [v];omega
  rw [eq]
  apply riseOff s t (by intro z d;unfold W at d;omega)
  rw [Rim.popAdd _ (j:=4*a+k+m) (by omega) (by omega),pop0 (l:=4*a+k+m) (by intros;unfold W;omega),
    popEq (Q:=P) (by intro z l b;unfold W;simp [l,b]),Nat.add_zero]
  exact p.right

theorem Split.guard (s : Bounds a c k m) (p : Split a c k m i P) (l : x≤3*a) :
    ¬goodAt a c off P x := by
  have := s.sum;have :=s.offset;have := s.l;have :=s.w;have :=p.d
  refine GapPass.cap (i:=i) s p.f (by omega) (by omega) ?_ |> fun h =>
    guardOff s p.f ((p.q 0 (by omega)).mpr (by omega))
      ((p.q 1 (by omega)).mpr (by omega)) p.top ?_ h x l
  all_goals intros;try rw [Nat.add_assoc]
  all_goals rw [p.q _ (by omega)];omega

#print axioms Split.flip
#print axioms Split.guard
end
end Screen.DuoPass.FanFifth
