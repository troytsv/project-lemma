module

public import Lemma034.CardTwins

@[expose] public section

namespace Chomp.Circuit
open Numbers Series Fan Exchange Box Spikes Actual Fence Garden
variable {S U V A B C D W : Pool} {m N x y i j k p q r n : Nat}
variable {L H I J R : List Nat} {f g w : Nat → Nat}
abbrev reach (L : List Nat) (r : Nat) :=
  (r=0 ∧ L.length%2=0 ∧ side L) ∨ pair L r

def reply (i r : Nat) : List Nat :=
  if i=0 then
    if r=0 then [9,10,1,2] else [9,10,2,3]
  else if i≤3 then
    if r=0 then [9,10,0,4,5,6,7,8] else if i=3 then [9,10,0,1] else [9,10,0,3]
  else if r=0 then [9,10,0,1,2,3] else if i≤5 then [9,10,0,6] else [9,10,0,4]

abbrev Reaches (i r : Nat) (R : List Nat) :=
  R ∈ ports ∧ both R ∧ meets (left tags [i]) R ∧ reach (left (left tags [i]) R) r

set_option synthInstance.maxSize 10000 in
set_option maxRecDepth 7000 in
set_option maxHeartbeats 900000 in
theorem fixes_all : ∀ i ∈ tags, ∀ r ∈ [0,1], Reaches i r (reply i r) := by decide

theorem Frame.reach (h : Frame S C D N f) (b : Balance S N f g w) (l : Valid L)
    (e : reach L r) : Aim S (see f L) N r :=
  e.elim (fun t => .inr ⟨t.1,h.under l t.2.2,by rw [h.size l,t.2.1]⟩)
    (fun t => .inl (h.twin b l t))

theorem trace.central (t : trace S C D f p R) (c : both R) :
    clears S C p ∧ clears S D p :=
  ⟨fun _ a => (t.2.2.1 _ a).mpr c.1,fun _ a => (t.2.2.2 _ a).mpr c.2⟩

theorem Frame.repair (h : Frame S C D N f) (b : Balance S N f g w) :
    Repairs S (see f tags) C D N := by
  rintro _ ⟨i,a,rfl⟩ r u
  obtain ⟨o,m,c,e⟩ := fixes_all i a r (by simp;omega)
  obtain ⟨p,z⟩ := h.has _ o
  have v := z.central m
  refine ⟨p,z.1,v.1,v.2,?_,?_⟩
  · obtain ⟨j,y,t⟩ := c
    obtain ⟨y,k⟩ := left_mem.mp y
    exact ⟨f j,⟨j,y,rfl⟩,fun s => k (List.mem_singleton.mpr (h.grid.2 _ y _ a s)),
      (z.2.1 j y).mpr t⟩
  rw [h.taken tag_ok a,z.less (tag_ok.left_ok [i])]
  exact h.reach b ((tag_ok.left_ok [i]).left_ok _) e
end Chomp.Circuit
