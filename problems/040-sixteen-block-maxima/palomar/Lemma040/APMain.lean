module

public import Lemma040.APAll
public import Lemma040.APUse

@[expose] public section

namespace Cov.PreJoin.All
open Book
set_option autoImplicit false

theorem books :
    Slice 0 0 1 t0 r0 ∧ Slice 1 0 1 t1 r1 ∧ Slice 2 0 3 t2 r2 ∧
    Slice 3 0 11 t3 r3 ∧ Slice 4 0 36 t4 r4 ∧ Slice 5 0 182 t5 r5 ∧
    Slice 6 0 1225 t6 r6 :=
  ⟨b0,b1,b2,b3,b4,b5,b6⟩

/-- Every source address, in these exact streams and with these targets. -/
theorem ranges :
    Band t0 t1 0 1 ∧ Band t1 t2 0 1 ∧ Band t2 t3 0 3 ∧
    Band t3 t4 0 11 ∧ Band t4 t5 0 36 ∧ Band t5 t6 0 182 :=
  ⟨out1,out2,out3,out4,out5,out6⟩

theorem layers :
    Layer t0 t1 ∧ Layer t1 t2 ∧ Layer t2 t3 ∧
    Layer t3 t4 ∧ Layer t4 t5 ∧ Layer t5 t6 :=
  ⟨layer b0 out1,layer b1 out2,layer b2 out3,
   layer b3 out4,layer b4 out5,layer b5 out6⟩

/-- The entire forward interface, with no supplied step premises. -/
theorem application :
    t0.rows = [[]] ∧
    (Slice 0 0 1 t0 r0 ∧ Slice 1 0 1 t1 r1 ∧ Slice 2 0 3 t2 r2 ∧
     Slice 3 0 11 t3 r3 ∧ Slice 4 0 36 t4 r4 ∧ Slice 5 0 182 t5 r5 ∧
     Slice 6 0 1225 t6 r6) ∧
    (Layer t0 t1 ∧ Layer t1 t2 ∧ Layer t2 t3 ∧
     Layer t3 t4 ∧ Layer t4 t5 ∧ Layer t5 t6) :=
  ⟨b0.stream,books,layers⟩

/-- Consume the six layers on the literal ordered lists. -/
theorem onRows :
    Live 0 r0 r1 ∧ Live 1 r1 r2 ∧ Live 2 r2 r3 ∧
    Live 3 r3 r4 ∧ Live 4 r4 r5 ∧ Live 5 r5 r6 := by
  obtain ⟨a,b,c,d,e,f⟩ := layers
  exact ⟨useLayer b0 b1 a,useLayer b1 b2 b,useLayer b2 b3 c,
    useLayer b3 b4 d,useLayer b4 b5 e,useLayer b5 b6 f⟩

theorem onCopies :
    Copies 0 r0 r1 ∧ Copies 1 r1 r2 ∧ Copies 2 r2 r3 ∧
    Copies 3 r3 r4 ∧ Copies 4 r4 r5 ∧ Copies 5 r5 r6 :=
  ⟨useBand b0 b1 out1,useBand b1 b2 out2,useBand b2 b3 out3,
   useBand b3 b4 out4,useBand b4 b5 out5,useBand b5 b6 out6⟩

/-- Every target has a path of genuine additions. No weight is involved. -/
theorem histories :
    (∀ A ∈ t0.rows, Reach A) ∧ (∀ A ∈ t1.rows, Reach A) ∧
    (∀ A ∈ t2.rows, Reach A) ∧ (∀ A ∈ t3.rows, Reach A) ∧
    (∀ A ∈ t4.rows, Reach A) ∧ (∀ A ∈ t5.rows, Reach A) ∧
    (∀ A ∈ t6.rows, Reach A) := by
  have root : ∀ A ∈ t0.rows, Reach A := by
    intro A h
    rw [application.1] at h
    obtain rfl := List.mem_singleton.mp h
    exact Reach.root
  have a := advance b1 root in1
  have b := advance b2 a in2
  have c := advance b3 b in3
  have d := advance b4 c in4
  have e := advance b5 d in5
  exact ⟨root,a,b,c,d,e,advance b6 e in6⟩

theorem indexed :
    t6.ready 6 ∧ t6.rows = r6 ∧ r6.length = 1225 ∧ (∀ i, t6.find i = r6[i]?) ∧
    (∀ i < 1225, ∃ A, t6.find i = some A ∧ r6[i]? = some A ∧
       Question.legal A ∧ A.length = 6 ∧ Reach A) ∧
    (∀ i, 1225 ≤ i → t6.find i = none) := by
  obtain ⟨valid,stream,len,lookup,_⟩ := b6.full
  have paths := histories.2.2.2.2.2.2
  refine ⟨valid,stream,len,lookup,?_,?_⟩
  · intro i bound
    have hi : i < r6.length := by rw [len]; exact bound
    have found := (lookup i).trans (List.getElem?_eq_getElem hi)
    obtain ⟨legal,n,line,mem⟩ := b6.fetch found
    exact ⟨_,found,line,legal,n,paths _ mem⟩
  · intro i bound
    rw [lookup]
    exact List.getElem?_eq_none (by rw [len]; exact bound)

end Cov.PreJoin.All
