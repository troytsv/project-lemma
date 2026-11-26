import TwentySampleFirstMarking

namespace CoverForty.TwentySample

/-- The remaining concrete certificate obligations, in the order of the marked catalogue.
The hypotheses each exclude every physical twenty-row sample at that marking. -/
theorem no_fifteen_of_remaining_markings
    (case1 : ∀ M, ¬ SampleModel 4 ![170,212,537,1121,263] M)
    (case2 : ∀ M, ¬ SampleModel 4 ![269,534,1066,2097,195] M)
    (case3 : ∀ M, ¬ SampleModel 4 ![195,534,1066,2097,269] M)
    (case4 : ∀ M, ¬ SampleModel 3 ![170,212,263,537,1121] M)
    (case5 : ∀ M, ¬ SampleModel 3 ![170,263,212,537,1121] M)
    (case6 : ∀ M, ¬ SampleModel 3 ![263,537,170,212,1121] M)
    (case7 : ∀ M, ¬ SampleModel 3 ![195,269,534,1066,2097] M)
    (case8 : ∀ M, ¬ SampleModel 3 ![269,534,195,1066,2097] M)
    (case9 : ∀ M, ¬ SampleModel 3 ![269,2097,195,534,1066] M)
    (case10 : ∀ M, ¬ SampleModel 2 ![170,212,263,537,1121] M)
    (case11 : ∀ M, ¬ SampleModel 2 ![170,263,212,537,1121] M)
    (case12 : ∀ M, ¬ SampleModel 2 ![263,537,170,212,1121] M)
    (case13 : ∀ M, ¬ SampleModel 2 ![195,269,534,1066,2097] M)
    (case14 : ∀ M, ¬ SampleModel 2 ![269,534,195,1066,2097] M)
    (case15 : ∀ M, ¬ SampleModel 2 ![269,2097,195,534,1066] M) :
    PublicationSpec.noFifteen := by
  intro h
  obtain ⟨d, ds, R, mem, M, model⟩ := unrestricted_sample h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ds
  rcases ds with rfl | rfl | rfl
  · change R ∈ [![170,212,263,537,1121], ![170,263,212,537,1121], ![263,537,170,212,1121], ![195,269,534,1066,2097], ![269,534,195,1066,2097], ![269,2097,195,534,1066]] at mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact case10 M model
    · exact case11 M model
    · exact case12 M model
    · exact case13 M model
    · exact case14 M model
    · exact case15 M model
  · change R ∈ [![170,212,263,537,1121], ![170,263,212,537,1121], ![263,537,170,212,1121], ![195,269,534,1066,2097], ![269,534,195,1066,2097], ![269,2097,195,534,1066]] at mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact case4 M model
    · exact case5 M model
    · exact case6 M model
    · exact case7 M model
    · exact case8 M model
    · exact case9 M model
  · change R ∈ [![212,263,537,1121,170], ![170,212,537,1121,263], ![269,534,1066,2097,195], ![195,534,1066,2097,269]] at mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl
    · exact no_first_marking M model
    · exact case1 M model
    · exact case2 M model
    · exact case3 M model

#print axioms no_fifteen_of_remaining_markings
end CoverForty.TwentySample
