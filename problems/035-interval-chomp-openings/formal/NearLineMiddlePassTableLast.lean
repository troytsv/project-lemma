import NearLineMiddlePassTilt
import NearLineMiddleLowCExitSpec
namespace NearPass.Table
open Interval NearRim Band
noncomputable section
variable {a c x y i j t : Nat} {P Q : Board}
set_option maxHeartbeats 1300000

open Name
variable {n : Name}

theorem origin (s : Size a c) : OriginLaw a c := originLaw s (lowLaw s) (common s).high

theorem State.noZed (s : Size a c) (v : State a c n P) (q : ¬P (3*a-3)) (r : ¬P (3*a-2)) :
    goodAt a c off (cut a c P (2*a-1)) (a+1) := by
  have := s.width;have := s.offset;have := s.odd;have := s.even
  let Q := duo a c P (2*a-1) (a+1)
  have kk : k a c=a+1-c := rfl
  have b : ∀ i, a≤i → i<2*a → (Q i ↔ i≠2*a-1 ∧ i≠a+1) := by
    intro i j t
    unfold Q; rw [duoBefore (by omega) (by omega),and_iff_right (v.prefixC _ j (by omega))]
  have h : ∀ i, 2*a≤i → (Q i ↔ i=2*a ∨ 2*a+k a c+1≤i ∧ i<3*a-3) := by
    intro i j
    unfold Q; rw [duoEq];unfold D
    constructor
    · rintro ⟨p,t⟩
      have : i≠3*a-3 := fun e=>q (e ▸ p)
      have : i≠3*a-2 := fun e=>r (e ▸ p)
      omega
    exact fun w=>⟨v.prefixC _ (by omega) (by omega),by omega⟩
  have c₀ : above a Q+2=2*a-a := by
    have c₁ : above a (cut a c P (2*a-1))+1=above a P :=
      dPop (by omega) (by omega) (by omega) (v.prefixC _ (by omega) (by omega))
    have c₂ : above a Q+1=above a (cut a c P (2*a-1)) :=
      dPop (by omega) (by omega) (by omega) (survives (v.prefixC _ (by omega) (by omega)) (by omega) (by omega))
    have c₃ : above a P=2*a-a := popfull (fun _ j t=>v.prefixC _ j (by omega))
    omega
  refine ⟨survives (v.prefixC _ (by omega) (by omega)) (by omega) (by omega),?_⟩
  apply (origin s).odd (P:=Q) (b:=2) _ (by omega) _ _ rfl
  · refine ⟨duoFrame v.toFrame (by omega) (by omega),
      (b _ (by omega) (by omega)).mpr (by omega),
      fun p=>by have := (b _ (by omega) (by omega)).mp p;omega,
      (h _ (by omega)).mpr (by omega),?_,?_⟩
    · intro z p;by_cases t : 2*a≤z
      · have := (h _ t).mp p;omega
      omega
    exact fun _ p j=>by have := (h _ (by omega)).mp p;omega
  · unfold Hall.F
    rw [Gap.add _ (j:=2*a+k a c+1) (by omega) (by omega),
      Gap.add _ (l:=2*a+k a c+1) (j:=3*a-3) (by omega) (by omega),
      pop0 (l:=2*a+k a c) (r:=2*a+k a c+1) (by intro z j t p;have := (h _ (by omega)).mp p;omega),
      popfull (l:=2*a+k a c+1) (r:=3*a-3) (fun _ _ _=>(h _ (by omega)).mpr (by omega)),
      pop0 (l:=3*a-3) (by intro z j t p;have := (h _ (by omega)).mp p;omega)]
    omega
  refine ⟨survives ((b _ (by omega) (by omega)).mpr (by omega)) (by omega) (by omega),?_⟩
  intro i l p;have := (b _ (by omega) (by omega)).mp p.1
  exact p.2 (.inl (by omega))

theorem State.noY (s : Size a c) (v : State a c n P) (ex : Exit2Law a c)
    (q : P (3*a-3)) (r : ¬P (3*a-2)) :
    goodAt a c off (cut a c P (2*a-1)) (2*a+(k a c-1)) := by
  have := s.width;have := s.offset
  have kk : k a c=a+1-c := rfl
  refine ⟨survives (v.prefixC _ (by omega) (by omega)) (by omega) (by omega),?_⟩
  apply ex (h:=a-2) (i:=k a c-1) (duoFrame v.toFrame (by omega) (by omega)) _ _ (.inl rfl) (.inr rfl)
  · intro j l t
    change duo a c P _ _ j ↔ _
    rw [duoBefore (by omega) (by omega),and_iff_right (v.prefixC _ l (by omega))];omega
  intro z l
  change duo a c P _ _ z ↔ _
  rw [duoEq];unfold D
  constructor
  · rintro ⟨p,t⟩;have : z≠3*a-2 := fun e=>r (e ▸ p);omega
  intro t
  by_cases d : z=3*a-3
  · exact ⟨d.symm ▸ q,by omega⟩
  exact ⟨v.prefixC _ (by omega) (by omega),by omega⟩

theorem State.last (s : Size a c) (v : State a c n P) (ex : Exit2Law a c) :
    ¬goodAt a c off P (2*a-1) := by
  by_cases r : P (3*a-2)
  · exact refute (lastB s (common s).high (common s).hall v.toFrame (v.bRow s) r)
  by_cases q : P (3*a-3)
  · exact refute (v.noY s ex q r)
  exact refute (v.noZed s q r)

#print axioms State.last

end
end NearPass.Table
