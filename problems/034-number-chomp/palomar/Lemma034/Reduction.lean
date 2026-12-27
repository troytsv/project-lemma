module

public import Lemma034.NumberChomp
public import Lemma034.CostTrace

@[expose] public section

/- Connect the program and its cost to the winner on the very same word.
   This proof does not use a complexity classification of the source game. -/
namespace Chomp.Loom.Cost
open Numbers Actual

theorem edge_list (a : Input) (i j : Nat) :
    a.arena.adjacent i j ↔ (i,j) ∈ a.edges ∨ (j,i) ∈ a.edges := by
  have step (x y : Nat) : (x,y) ∈ a.edges ↔
      ∃ e, e<a.arena.m ∧ x=a.arena.vertex e false ∧ y=a.arena.vertex e true := by
    constructor
    · intro h
      obtain ⟨e,he,v⟩ := List.mem_iff_getElem.mp h
      exact ⟨e,he,by simp [Input.arena,List.getElem?_eq_getElem he,v]⟩
    rintro ⟨e,he,p,q⟩
    change e<a.edges.length at he
    simp only [Input.arena,List.getElem?_eq_getElem he,Option.getD_some] at p q
    subst x y
    exact List.getElem_mem he
  rw [step i j,step j i]
  constructor
  · rintro ⟨e,u,t|t⟩
    · exact .inl ⟨e,u,t⟩
    · exact .inr ⟨e,u,t⟩
  rintro (⟨e,u,t⟩|⟨e,u,t⟩)
  · exact ⟨e,u,.inl t⟩
  · exact ⟨e,u,.inr t⟩

theorem encoded_reduction :
    ∃ t p, Program (fun a : Input => instanceOf a.arena) t ∧ Polynomial p ∧
      ∀ a : Input, let w := instanceOf a.arena
                   let S := decodeTable w
                   let m := 80*unitSize a.vertices a.edges.length
                   bill (fun g : Input => instanceOf g.arena) t a ≤ p (a.vertices+a.edges.length) ∧
                   Numerical S m ∧ m%2=0 ∧ m<w.length ∧ w.length<2*m ∧
                   ¬S (w.length-1) ∧ (∀ y, w.length≤y → S y) ∧
                   ((∃ x, starts S x) ↔ a.arena.kayles a.vertices (fun i => i<a.vertices)) ∧
                   (starts S m ↔ a.arena.kayles a.vertices (fun i => i<a.vertices)) := by
  obtain ⟨t,p,u,v,cost⟩ := polynomial_time
  refine ⟨t,p,u,v,fun a => ?_⟩
  have g := number_chomp a.arena
  exact ⟨cost a,g.1,g.2.1,g.2.2.2.2⟩

def emptyGraph : Input := ⟨0,[],by simp⟩
def oneVertex : Input := ⟨1,[],by simp⟩

theorem two_graphs :
    (¬∃ x, starts (decodeTable (instanceOf emptyGraph.arena)) x) ∧
    starts (decodeTable (instanceOf oneVertex.arena)) (80*unitSize 1 0) := by
  constructor
  · intro w
    exact (table_winner emptyGraph.arena).mp w
  · have h := (number_chomp oneVertex.arena).2.2.2.2.2.2.2.2.2
    exact h.mpr ⟨0,by decide,by decide,id⟩

end Chomp.Loom.Cost
