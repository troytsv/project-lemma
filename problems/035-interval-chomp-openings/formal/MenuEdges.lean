import MenuWall
namespace Twins
open JournalSix Fixed Interval
noncomputable section
variable {a c i k h q d n u t j v w : Nat} {P : Board}

open Gap
variable {x y z b e : Nat}

theorem Room.ends (m : Room a c) (p : x=2*a ∨ x=3*a-1)
    (t : Answer a c x y) (b : y<2*a) :
    (y=a ∧ x=2*a) ∨
    (a+c-1≤y ∧ y+c≤2*a ∧ ((x=2*a ∧ y%2=0) ∨ (x=3*a-1 ∧ y%2=1))) := by
  have := m.big; have := m.three; have := m.oc; have := m.oa
  have w := t.real m.reg (by omega)
  have := m.kind w.1.1
  let i := y-a
  have eq : y=a+i := by unfold i;omega
  have u : i+c≤a := by omega
  rw [eq] at w
  have e := contact m.reg ((whole a c (2*a) (Physical.Board a c)).cutAt (x:=x) (by omega)) u
  have res := (result e.2.1).mp w.2
  have par : M a c (duo a c (Physical.Board a c) x (a+i))%2=
      N a c (duo a c (Physical.Board a c) x (a+i))%2 := by
    unfold duo
    rcases res with r|r
    · rw [r.2.1,r.2.2.1]
    rw [r.1,r.2.1]
  obtain ⟨z,h,_⟩ := counts (P:=cut a c (Physical.Board a c) x) m.reg u
  unfold duo at par
  rw [z,h] at par
  have rr (l r : Nat) (j : 2*a≤l) (k : r≤3*a) :
      pop (cut a c (Physical.Board a c) x) l r =
        r-l-(if l≤x ∧ x<r then 1 else 0) := by
    split
    · rename_i g
      have d := popDrop (P:=Physical.Board a c) (Q:=cut a c (Physical.Board a c) x)
        g.1 g.2 (m.upper (by omega)) (by
          intro t l h; apply and_congr_right; intro;unfold D;omega)
      rw [popfull (P:=Physical.Board a c) (fun _ j _ => m.upper (by omega))] at d
      omega
    rw [popfull (P:=cut a c (Physical.Board a c) x) (by
      intro t l h;exact ⟨m.upper (by omega),by unfold D;omega⟩)];omega
  rw [rr _ _ (by omega) (by omega),rr _ _ (by omega) (by omega)] at par
  clear z h e res w t m rr
  rcases p with rfl | rfl
  · rw [ite_eq_right (show ¬(3*a-c+i+1≤2*a ∧ 2*a<3*a) by omega)] at par
    by_cases g : i=0
    · exact .inl ⟨by omega,rfl⟩
    rw [ite_eq_left (show 2*a≤2*a ∧ 2*a<2*a+i by omega)] at par
    exact .inr ⟨by omega,by omega,.inl ⟨rfl,by omega⟩⟩
  rw [ite_eq_right (show ¬ (2*a≤3*a-1 ∧ 3*a-1<2*a+i) by omega)] at par
  split at par
  · omega
  exact .inr ⟨by omega,by omega,.inr ⟨rfl,by omega⟩⟩


end
end Twins
