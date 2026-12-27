module

public import Lemma034.CardSpec

@[expose] public section

namespace Chomp.Circuit
open Numbers Series Fan Exchange Box Spikes Actual Fence Garden
variable {S U V A B C D W : Pool} {m N x y i j k p q r n : Nat}
variable {L H I J R : List Nat} {f g w : Nat → Nat}
theorem see_mono (l : over L R) : subset (see f L) (see f R) :=
  fun _ ⟨i,b,e⟩ => ⟨i,l i b,e⟩

theorem Marks.sub (u : Marks f N L) (l : over R L) : Marks f N R :=
  ⟨fun i b => u.1 _ (l i b),fun i b j c => u.2 _ (l i b) _ (l j c)⟩

theorem Marks.read (u : Marks f N L) (b : i∈L) (l : over R L) :
    see f R (f i) ↔ i∈R :=
  ⟨fun ⟨j,c,e⟩ => (u.2 _ (l j c) _ b e) ▸ c,fun c => ⟨i,c,rfl⟩⟩

theorem Marks.size (u : Marks f N L) (d : L.Nodup) : num N (see f L)=L.length := by
  induction L with
  | nil => exact zcount _ fun i ⟨_,b,_⟩ => by simp at b
  | cons i L ih =>
    obtain ⟨b,e⟩ := List.nodup_cons.mp d
    have z : over L (i::L) := fun _ => List.mem_cons_of_mem i
    have v : i∈i::L := .head _
    have t := take_one (V:=see f L) (U:=see f (i::L)) (u.1 i v) ⟨i,v,rfl⟩
    have q := ih (u.sub z) e
    have r : ∀ j, j<N → (see f L j ↔ see f (i::L) j ∧ j≠f i) := by
      intro j _
      constructor
      · rintro h
        exact ⟨see_mono z _ h,fun a => b ((u.read v z).mp (a ▸ h))⟩
      rintro ⟨⟨k,c,rfl⟩,w⟩
      exact ⟨k,(List.mem_cons.mp c).resolve_left (fun a => w (congrArg f a)),rfl⟩
    rw [List.length_cons]
    have := t r
    omega

theorem trace.less (t : trace S C D f p R) (l : Valid L) :
    remove S (see f L) p=see f (left L R) := by
  funext x
  apply propext
  constructor
  · rintro ⟨⟨i,b,rfl⟩,e⟩
    exact ⟨i,left_mem.mpr ⟨b,fun a => e ((t.2.1 i (l.2 i b)).mpr a)⟩,rfl⟩
  rintro ⟨i,b,rfl⟩
  obtain ⟨b,e⟩ := left_mem.mp b
  exact ⟨⟨i,b,rfl⟩,fun a => e ((t.2.1 i (l.2 i b)).mp a)⟩

theorem trace.hit (t : trace S C D f p R) (l : Valid L) :
    support S (see f L) p ↔ meets L R := by
  constructor
  · rintro ⟨_,_,⟨i,b,rfl⟩,e⟩
    exact ⟨i,b,(t.2.1 i (l.2 i b)).mp e⟩
  rintro ⟨i,b,e⟩
  exact ⟨t.1,_,⟨i,b,rfl⟩,(t.2.1 i (l.2 i b)).mpr e⟩

theorem trace.common (t : trace S C D f p R) (l : Valid L) (u : over L R) :
    clears S (see f L) p := by
  rintro _ ⟨i,b,rfl⟩
  exact (t.2.1 i (l.2 i b)).mpr (u i b)

theorem Frame.taken (h : Frame S C D N f) (l : Valid L) (t : i∈tags) :
    (fun x => see f L x ∧ x≠f i)=see f (left L [i]) := by
  funext x
  apply propext
  constructor
  · rintro ⟨⟨j,b,rfl⟩,e⟩
    exact ⟨j,left_mem.mpr ⟨b,fun a => e (congrArg f (List.mem_singleton.mp a))⟩,rfl⟩
  rintro ⟨j,b,rfl⟩
  obtain ⟨b,e⟩ := left_mem.mp b
  exact ⟨⟨j,b,rfl⟩,fun a => e (List.mem_singleton.mpr (h.grid.2 j (l.2 j b) _ t a))⟩
end Chomp.Circuit
