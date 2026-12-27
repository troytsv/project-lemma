import Eight29Catalog
import ArchSpanFinal
namespace Eight29
open Interval
theorem physical {U:Nat→Book} (h:Region U 0 415) :
    Silent 29 8 (Physical.Board 29 8) 639 := by
  have s : Current.Wide.Arch.Span.Data 29 8 21 7 :=
    ⟨⟨by decide,by decide,by decide,by decide,by decide⟩,by decide,by decide⟩
  have q:Local 29 8 off (Physical.Board 29 8) 224 Eight29.free off :=
    Current.Wide.Arch.Span.lower s
  have any:∀ i,29≤i→Eight29.free i := fun _ _=>.inr (by omega)
  have above := fullAfter (a:=29) (c:=8) (b:=224) (by unfold Interval.Region;omega) (by omega)
  intro P f x l g
  have frozen : Frozen 29 8 (Physical.Board 29 8) 224 Eight29.free P := by
    refine ⟨⟨f.1,fun _ v=>f.2.1 _ (by omega),f.2.2⟩,?_⟩
    intro z p k
    by_cases v : z<253
    · exact f.2.1 z (by omega) p
    exact False.elim (k ⟨z-224,any _ (by omega),by omega⟩)
  have view:Front 29 8 Eight29.free 415 (slide 224 Eight29.free P) := by
    refine ⟨fun _ p=>p.1,fun i v p=>⟨p,f.2.1 _ (by omega) (above i)⟩,?_⟩
    intro y py z pz d
    exact ⟨pz,f.2.2 (224+y) py.2 (224+z) (above z) (by unfold D at d ⊢;omega)⟩
  obtain ⟨j,t,v⟩:=((q.gate any).moves frozen (fun u=>u)).mp g
  exact silent h _ view j (by omega) v
#print axioms physical
end Eight29
