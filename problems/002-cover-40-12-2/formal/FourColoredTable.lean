import FiveSurvivors

namespace CoverForty.CoreExtend
open Finset Incidence

def fourSources : List (Masks 5) := [![15,113,897,1170,7169],![170,212,263,537,1121],![195,269,534,1066,2097]]
def markedFour : List (Masks 5) := [![113,897,1170,7169,15],![15,113,897,7169,1170],![212,263,537,1121,170],![170,212,537,1121,263],![269,534,1066,2097,195],![195,534,1066,2097,269]]

def movesMark (R : Masks 5) (j : Fin 5) : Prop :=
    ∃ S ∈ markedFour, ∃ ρ : Equiv.Perm (Fin 5), ∃ η : Equiv.Perm Block,
      ρ j = 4 ∧ ∀ i, (decode R i).map η.toEmbedding = decode S (ρ i)

private theorem build {R : Masks 5} {j : Fin 5} (S : Masks 5) (mem : S ∈ markedFour)
    (f : Fin 5 → Fin 5) (g : Block → Block) (fi : Function.Injective f) (gi : Function.Injective g)
    (mark : f j = 4) (rows : ∀ i, (decode R i).image g = decode S (f i)) : movesMark R j := by
  let ρ := Equiv.ofBijective f (Finite.injective_iff_bijective.mp fi)
  let η := Equiv.ofBijective g (Finite.injective_iff_bijective.mp gi)
  exact ⟨S,mem,ρ,η,mark,fun i => (map_eq_image η.toEmbedding _).trans (rows i)⟩

theorem marked_four_complete {R : Masks 5} (mem : R ∈ fourSources) (j : Fin 5) : movesMark R j := by
  simp only [fourSources,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl
  · fin_cases j
    · exact build ![113,897,1170,7169,15] (by decide +kernel) ![4,0,1,2,3]
        ![0,1,2,3,4,5,6,7,8,9,10,11,12,13,14] (by unfold Function.Injective; decide +kernel)
        (by unfold Function.Injective; decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact build ![113,897,1170,7169,15] (by decide +kernel) ![0,4,1,2,3]
        ![0,4,5,6,1,2,3,7,8,9,10,11,12,13,14] (by unfold Function.Injective; decide +kernel)
        (by unfold Function.Injective; decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact build ![113,897,1170,7169,15] (by decide +kernel) ![0,1,4,2,3]
        ![0,4,5,6,7,8,9,1,2,3,10,11,12,13,14] (by unfold Function.Injective; decide +kernel)
        (by unfold Function.Injective; decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact build ![15,113,897,7169,1170] (by decide +kernel) ![0,1,2,4,3]
        ![0,1,2,3,4,5,6,7,8,9,10,11,12,13,14] (by unfold Function.Injective; decide +kernel)
        (by unfold Function.Injective; decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact build ![113,897,1170,7169,15] (by decide +kernel) ![0,1,3,2,4]
        ![0,4,5,6,7,8,9,10,11,12,1,2,3,13,14] (by unfold Function.Injective; decide +kernel)
        (by unfold Function.Injective; decide +kernel) (by decide +kernel) (by decide +kernel)
  · fin_cases j
    · exact build ![212,263,537,1121,170] (by decide +kernel) ![4,0,1,2,3]
        ![0,1,2,3,4,5,6,7,8,9,10,11,12,13,14] (by unfold Function.Injective; decide +kernel)
        (by unfold Function.Injective; decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact build ![212,263,537,1121,170] (by decide +kernel) ![0,4,1,2,3]
        ![0,2,1,4,3,6,5,7,8,9,10,11,12,13,14] (by unfold Function.Injective; decide +kernel)
        (by unfold Function.Injective; decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact build ![170,212,537,1121,263] (by decide +kernel) ![0,1,4,2,3]
        ![0,1,2,3,4,5,6,7,8,9,10,11,12,13,14] (by unfold Function.Injective; decide +kernel)
        (by unfold Function.Injective; decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact build ![170,212,537,1121,263] (by decide +kernel) ![0,1,2,4,3]
        ![0,3,4,1,2,5,6,7,9,8,10,11,12,13,14] (by unfold Function.Injective; decide +kernel)
        (by unfold Function.Injective; decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact build ![170,212,537,1121,263] (by decide +kernel) ![0,1,2,3,4]
        ![0,3,4,5,6,1,2,7,9,10,8,11,12,13,14] (by unfold Function.Injective; decide +kernel)
        (by unfold Function.Injective; decide +kernel) (by decide +kernel) (by decide +kernel)
  · fin_cases j
    · exact build ![269,534,1066,2097,195] (by decide +kernel) ![4,0,1,2,3]
        ![0,1,2,3,4,5,6,7,8,9,10,11,12,13,14] (by unfold Function.Injective; decide +kernel)
        (by unfold Function.Injective; decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact build ![195,534,1066,2097,269] (by decide +kernel) ![0,4,1,2,3]
        ![0,1,2,3,4,5,6,7,8,9,10,11,12,13,14] (by unfold Function.Injective; decide +kernel)
        (by unfold Function.Injective; decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact build ![195,534,1066,2097,269] (by decide +kernel) ![0,1,4,3,2]
        ![1,0,2,4,3,5,6,7,9,8,11,10,12,13,14] (by unfold Function.Injective; decide +kernel)
        (by unfold Function.Injective; decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact build ![195,534,1066,2097,269] (by decide +kernel) ![0,1,3,4,2]
        ![1,0,4,2,5,3,6,7,9,11,8,10,12,13,14] (by unfold Function.Injective; decide +kernel)
        (by unfold Function.Injective; decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact build ![195,534,1066,2097,269] (by decide +kernel) ![0,3,1,2,4]
        ![0,1,4,5,2,3,6,7,11,9,10,8,12,13,14] (by unfold Function.Injective; decide +kernel)
        (by unfold Function.Injective; decide +kernel) (by decide +kernel) (by decide +kernel)

#print axioms marked_four_complete
end CoverForty.CoreExtend
