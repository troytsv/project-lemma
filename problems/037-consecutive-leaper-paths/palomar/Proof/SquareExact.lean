module

public import Proof.Stock
public import Proof.BoardRead
public import Proof.EvenGem
public import Proof.Nonsquare

@[expose] public section
namespace Thin
namespace Gem
open Square ThinWrap

variable {r : ℕ}

theorem book (hr : 3≤r) :
    ∃ T : Trace V, Route r T ∧ Square.limitAt r false ≤ T.n ∧
      T.first=tipA r ∧ T.last=tipB r ∧ Rich r T := by
  have g : 3≤(r:Int) := by omega
  obtain ⟨z,h,s⟩ : ∃ z : Int, (z=if (r:Int)%2=0 then 0 else (r:Int)) ∧
      Arc r (matrix r) (panels r) (.base (r,z)) (.base (0,r)) := by
    by_cases e : (r:Int)%2=0
    · exact ⟨0,by rw [ite_eq_left e],even_chain g e true⟩
    exact ⟨r,by rw [ite_eq_right e],(odd_board g (by omega)).1⟩
  obtain ⟨P,p⟩ := s
  obtain ⟨T,t,q,bits⟩ := attachTips g h p
  have v := full_stock (r:=r) p
  have b := (enough r).1
  exact ⟨T,q,by omega,bits⟩

theorem wheel (hr : 3≤r) :
    ∃ T : Trace V, Route r T ∧ hop r T.last T.first ∧ Square.limitAt r true ≤ T.n ∧ Rich r T := by
  have g : 3≤(r:Int) := by omega
  have e := (enough r).2
  by_cases v : r%2=0
  · rw [ite_eq_left v] at e
    have par : (r:Int)%2=0 := by omega
    obtain ⟨s,t,⟨P,p⟩,u⟩ := residual_ring g par (even_chain g par false)
    have a := near_stock (r:=r) p
    obtain ⟨T,h,q,k,bits⟩ := mappedCycle g p (fun _ _ y => y.1) u
    exact ⟨T,q,k,by omega,bits⟩
  rw [ite_eq_right v] at e
  obtain ⟨s,t,⟨P,p⟩,u⟩ := (odd_board g (by omega)).2
  have a := full_stock (r:=r) p
  obtain ⟨T,h,q,k,bits⟩ := mappedCycle g p (fun _ _ y => y) u
  exact ⟨T,q,k,by omega,bits⟩

theorem exact_square (hr : 3≤r) :
    exactAt r (3*r+1) (3*r+1) (limitAt r false) (limitAt r true) := by
  have path (m : ℕ) (h : OpenAt r (3*r+1) (3*r+1) m) : m ≤ limitAt r false := by
    obtain ⟨f,t⟩ := h
    exact (cap (c:=false) hr t (by simp)).1
  have cycle (m : ℕ) (h : ClosedAt r (3*r+1) (3*r+1) m) : m ≤ limitAt r true := by
    obtain ⟨f,t,b⟩ := h
    exact (cap (c:=true) hr t (fun _ => b)).1
  refine ⟨⟨?_,path⟩,⟨?_,cycle⟩⟩
  · obtain ⟨T,g,b,_⟩ := book hr
    obtain ⟨P,v,p,_⟩ := portray g
    obtain ⟨f,w,_⟩ := read_trail p rfl
    have q : OpenAt r (3*r+1) (3*r+1) P.n := ⟨f,w⟩
    have eq := Nat.le_antisymm (path _ q) (show limitAt r false≤P.n by omega)
    exact eq ▸ q
  obtain ⟨T,g,h,b,_⟩ := wheel hr
  obtain ⟨P,v,_,p,_⟩ := portray g
  have a := nontrivial hr true
  have q := read_loop (p h) rfl (by omega)
  have eq := Nat.le_antisymm (cycle _ q) (show limitAt r true≤P.n by omega)
  exact eq ▸ q

end Gem
end Thin
