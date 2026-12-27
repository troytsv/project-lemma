module

public import Lemma034.MatchGame

@[expose] public section

namespace Chomp.Match
open Numbers Box Series Actual Garden
variable {S U V A B C D E W X M Z H : Pool} {m N x y i j k a p q t : Nat}
variable {f v : Nat → Nat} {K : Chain.Arena} {G : Chain.Net}
structure Encodes (S X C : Pool) (N a : Nat) (G : Chain.Net) (v : Nat → Nat) : Prop where
  key : X a
  ids : numbered G.n N v
  image : maps (gone X a) G.graph.allVars G.n v
  dim : num N (sees S C a)%2=0
  rows : ∀ i, i<G.n → num N (sees S C (v i))%2=1
  heads : ∀ i, i<G.n → (num N (countBoth S C (v i) a)%2=1 ↔ G.head i)
  edges : between S (remove S C a) N G v G.graph.allVars
  small : sparse S (remove S C a) G.n v G.graph.allVars

namespace Encodes
variable (h : Encodes S X C N a G v) (o : num N C%2=1)
include h o

theorem solo : Solo S X C N a := by
  have := h.dim
  have := hit_count S C N a
  refine ⟨h.key,by omega,?_⟩
  intro i u t
  apply Classical.byContradiction
  intro e
  obtain ⟨j,b,_,rfl⟩ := (h.image i).mp ⟨u,e⟩
  have := hit_count S C N (v j)
  have := h.rows j b
  omega

theorem fits : Fits S (gone X a) (remove S C a) G.graph.allVars N G v := by
  have root := (h.solo o).2.1
  refine ⟨h.ids,h.image,root,?_,h.edges,h.small⟩
  intro i b _
  rw [turn o root,h.heads _ b,G.initial b]
  have := h.rows i b
  have := hit_count S C N (v i)
  by_cases w : G.head i <;> simp only [w,not_true_eq_false,not_false_eq_true,
    iff_false,iff_true] <;> omega

theorem opposite (b : a<N) :
    Garden.cold S N X C ↔ ¬G.graph.cold G.graph.allVars := by
  rw [Garden.cold_rule,← (h.fits o).outcome]
  exact ⟨fun l e => l ⟨a,b,h.key,(h.solo o).2.1,e⟩,
    fun u ⟨i,_,e,t,l⟩ => u ((h.solo o).2.2 i e t ▸ l)⟩
end Encodes

theorem kayles (h : Encodes S X C N a K.net v) (o : num N C%2=1) (b : a<N) :
    Garden.cold S N X C ↔ K.kayles K.n K.board := by
  rw [h.opposite o b,← show K.game=K.net.graph from rfl,K.convert,Classical.not_not]

end Chomp.Match
