module

public import Lemma034.SlateDesk

@[expose] public section

namespace Chomp.Table
open Numbers Series Fan Exchange Box Spikes Actual Fence Garden Band Circuit
variable {S C D E W T X M G U V A B : Pool} {J d m N x y i j k p q r a b : Nat}
variable {L I R : List Nat} {f g w v h : Nat → Nat}
variable {P Y : Bool → Pool} {K : Chain.Arena} {Z : Chain.Net}
namespace Site
variable (l : Site S E W T J d m)
include l

theorem bdU (t : T i) : top J m+i<endN J d m := by
  have := l.loc.tRange t
  unfold top endN
  omega

theorem bdL (t : E p) : bot J m+p<endN J d m := by
  have := l.loc.low _ t
  unfold bot endN
  omega

theorem highId (h : into T f L) : Marks (push (top J m) f) (endN J d m) L :=
  ⟨fun _ a => l.bdU (h.1 _ a),fun i a j b e => h.2 i a j b (Nat.add_left_cancel e)⟩

theorem lowId (h : into E g L) : Marks (push (bot J m) g) (endN J d m) L :=
  ⟨fun _ a => l.bdL (h.1 _ a),fun i a j b e => h.2 i a j b (Nat.add_left_cancel e)⟩

theorem reachesAt (u : E p) (t : subset U T) :
    underTop S (shift (top J m) U) (bot J m+p) ↔ reaches E U p := by
  constructor
  · rintro ⟨_,⟨i,a,rfl⟩,v⟩
    exact ⟨i,a,(l.row u (t i a)).mp v⟩
  rintro ⟨i,a,v⟩
  exact ⟨_,⟨i,a,rfl⟩,(l.row u (t i a)).mpr v⟩

theorem on_grid (u : Atom S p) (t : subset U T)
    (a : underTop S (shift (top J m) U) p) : shift (bot J m) E p := by
  obtain ⟨_,⟨i,b,rfl⟩,v⟩ := a
  exact l.named u (t _ b) v

theorem spare (p' : Atom S p) (t : subset U T) (u : ¬shift (bot J m) E p) :
    ignores S (shift (top J m) U) p :=
  fun i a e => u (l.on_grid p' t ⟨i,a,e⟩)

theorem blind (u : E p) (t : subset U T) (b : ¬reaches E U p) :
    ignores S (shift (top J m) U) (bot J m+p) :=
  fun i a e => b ((l.reachesAt u t).mp ⟨i,a,e⟩)

theorem covers (u : E p) (t : subset U T) (b : fullRow E U p) :
    clears S (shift (top J m) U) (bot J m+p) := by
  rintro _ ⟨i,a,rfl⟩
  exact (l.row u (t _ a)).mpr (b _ a)

theorem distinct (u : E p) (t : subset U T) (b : simple E U p) :
    plain S (shift (top J m) U) (bot J m+p) := by
  rintro _ _ ⟨i,a,rfl⟩ ⟨j,c,rfl⟩ e e'
  exact congrArg (top J m+·) (b i j a c ((l.row u (t _ a)).mp e)
    ((l.row u (t _ c)).mp e'))

end Site
end Chomp.Table
