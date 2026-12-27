module

public import Proof.Compare
public import Proof.Expected
public import Proof.Uniform

@[expose] public section
namespace Compare
open Absolute

theorem position_exact {r n : ℕ} (hr : 3≤r) (hn : 3*r+4≤n) :
    MiddlePositions r n := by
  intro x y k mx my
  have e : (if (x.1.val+x.2.val+r)%2=0 then 2*(((r+1)*n+1)/2)
            else 2*(((r+1)*n)/2)) = Thin.portion r n (Thin.tone x) := by
    unfold Thin.portion Thin.tone
    split <;> omega
  simp only [Occurs,Position,dist,e,bound,path]
  exact Thin.rectangle_positions hr hn x y mx my k

theorem all : Expected.Table := by
  intro r n hr hn
  obtain ⟨⟨⟨⟨p,g⟩,b⟩,⟨⟨q,h⟩,d⟩⟩,_⟩ := Thin.uniform hr hn
  refine ⟨⟨p,path.mpr g⟩,?_,⟨q,cycle.mpr h⟩,?_,fun f => position_exact hr f⟩
  · exact fun t v u => b t ⟨v,path.mp u⟩
  exact fun t v u => d t ⟨v,cycle.mp u⟩

end Compare
