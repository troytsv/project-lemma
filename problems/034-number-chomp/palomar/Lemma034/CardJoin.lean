module

public import Lemma034.CardWall

@[expose] public section

namespace Chomp.Circuit
open Numbers Series Fan Exchange Box Spikes Actual Fence Garden
variable {S U V A B C D W : Pool} {m N x y i j k p q r n : Nat}
variable {L H I J R : List Nat} {f g w : Nat → Nat}
theorem Frame.pattern (h : Frame S C D N f) (b : Balance S N f g w) :
    Pattern S (see f tags) C D N := by
  refine ⟨h.wc,h.wd,h.cd,h.repair b,fun _ => h.wall b,?_,?_,b.parity tag_ok,h.sides⟩
  · obtain ⟨p,t⟩ := h.has [9] (by decide)
    refine ⟨p,t.1,fun i a => (t.2.2.1 i a).mpr (by decide),?_⟩
    rintro i (⟨j,r,rfl⟩|a) e
    · exact (by decide : 9∉tags) (List.mem_singleton.mp ((t.2.1 j r).mp e) ▸ r)
    exact (by decide : 10∉([9] : List Nat)) ((t.2.2.2 i a).mp e)
  obtain ⟨p,t⟩ := h.has [10] (by decide)
  refine ⟨p,t.1,fun i a => (t.2.2.2 i a).mpr (by decide),?_⟩
  rintro i (⟨j,r,rfl⟩|a) e
  · exact (by decide : 10∉tags) (List.mem_singleton.mp ((t.2.1 j r).mp e) ▸ r)
  exact (by decide : 9∉([10] : List Nat)) ((t.2.2.1 i a).mp e)
end Chomp.Circuit
