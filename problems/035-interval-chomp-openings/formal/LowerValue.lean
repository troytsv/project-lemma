import Spurs
namespace Twins
open JournalSix Fixed Interval
noncomputable section
variable {a c i k h q d n u t j v w : Nat} {P : Board}


namespace Fork
variable {x : Key} {g : Fork}
theorem below (h : g.sound) (t : g.n<g.value) :
    ∃ x, (∀ j, x≠.reply j) ∧ g.fits x ∧ (g.move x).n=(g.move x).value := by
  by_cases z : g.z=true
  · obtain ⟨a,b,d⟩ := h z
    simp [value,z] at t
    by_cases e : g.n=g.l
    · exact ⟨.join,by simp,z,by simp [move,value,a,b,e]⟩
    by_cases e0 : g.n=0
    · exact ⟨.row 0,by simp,d,by simp [move,value,a,b,e0]⟩
    let p := if g.n%2=0 then g.n-1 else g.n+1
    have u : 0<p ∧ p<g.l := by unfold p;split at t <;> split <;> omega
    refine ⟨.row p,by simp,u.2,?_⟩
    simp [move,z,value,show p≠0 by omega]
    unfold p
    split <;> split <;> omega
  by_cases e : g.u=g.v
  · simp [value,z,e] at t
    have u : g.z=false := by simp_all
    exact ⟨.row g.n,by simp,t,by simp [move,u,value,e]⟩
  simp [value,z,e] at t
  by_cases eq : g.n=g.l
  · by_cases u : g.u=true
    · exact ⟨.one,by simp,u,by simp [move,value,eq,show g.v=false by grind]⟩
    exact ⟨.two,by simp,show g.v=true by grind,by simp [move,value,eq,show g.u=false by grind]⟩
  have f : g.z=false := by simp_all
  refine ⟨.row (Fixed.swap g.n),by simp,?_,?_⟩
  · change Fixed.swap g.n < g.l; unfold Fixed.swap; split at t <;> split <;> omega
  simp [value,move,f,e]
  unfold Fixed.swap
  split <;> split <;> omega

theorem balance (h : g.sound) (l : g.value≠g.n) :
    ∃ y, g.fits y ∧ (g.move y).n=(g.move y).value ∧
      (g.value<g.n → ∃ j, y=.reply j) := by
  by_cases b : g.value<g.n
  · exact ⟨.reply g.value,b,rfl,fun _ => ⟨_,rfl⟩⟩
  obtain ⟨x,_,e,t⟩ := below h (by omega)
  exact ⟨x,e,t,by intro g;omega⟩

theorem answer (h : g.sound) (s : g.n=g.value) (f : g.fits x) :
    ∃ y, (g.move x).fits y ∧ ((g.move x).move y).n=((g.move x).move y).value ∧
      (¬g.openTop → ∃ j, x=.reply j ∨ y=.reply j) := by
  obtain ⟨y,e,t,b⟩ := balance (after h f) (Ne.symm (changes h f s))
  refine ⟨y,e,t,?_⟩
  intro u
  by_cases a : ∃ j,x=.reply j
  · obtain ⟨j,rfl⟩ := a; exact ⟨_,.inl rfl⟩
  have l : (g.move x).n=g.n := by cases x <;> simp_all [move]
  have := drops h f u (by simpa using a)
  obtain ⟨j,w⟩ := b (by omega)
  exact ⟨j,.inr w⟩
end Fork

#print axioms Fork.answer

end
end Twins
