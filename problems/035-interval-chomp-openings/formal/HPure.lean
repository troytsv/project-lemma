import HEnd
namespace EvenH
open Interval Layers
open EvenBase (triple)
noncomputable section
variable {a c r d x y b i j l k t v z n : Nat} {P Q : Board}

theorem safeOdd (g : Frame a c r d) (s : Row a c d P) (m : ¬triple a P)
    (o : bot a P%2=1) : ∃ x, x<a ∧ P x ∧ ¬triple a (cut a c P x) := by
  have := g.eq; have := g.len; have := g.width; have := g.four
  have := g.even; have := g.dEven; have := g.par
  by_cases t : pop P 0 d≠0
  · obtain ⟨x,_,f,p⟩ := popPoint t
    exact ⟨x,by omega,p,mt (sameGuard g (.inl (by omega))).mp m⟩
  by_cases all : P (a-3) ∧ P (a-2) ∧ P (a-1)
  · refine ⟨a-3,by omega,all.1,fun t => t.1 ⟨all.2.2,by unfold D; omega⟩⟩
  have := endCount g s
  have z : P (a-1) ∧ ¬P (a-2) ∧ ¬P (a-3) := by
    unfold triple at m
    rcases digit P (a-3) with ⟨u,v⟩|⟨u,v⟩ <;>
      rcases digit P (a-2) with ⟨y,z⟩|⟨y,z⟩ <;>
      rcases digit P (a-1) with ⟨b,e⟩|⟨b,e⟩ <;>
      simp [v,z,e] at all m ⊢ <;> omega
  exact ⟨a-1,by omega,z.1,fun f => z.2.2 (f.2.mpr (fun q => z.2.1 q.1)).1⟩

theorem bare (g : Frame a c r d) (s : Row a c d P) (size : ∀ z, P z → z<a) :
    Loss a c (triple a) P ↔ ¬triple a P ∧ bot a P%2=0 := by
  induction n : bot a P using Nat.strongRecOn generalizing P with
  | ind k ih =>
    have step (x) (p : P x) : Loss a c (triple a) (cut a c P x) ↔
        ¬triple a (cut a c P x) ∧ bot a (cut a c P x)%2=0 := by
      have := bd (size _ p) p c
      exact ih _ (by omega) (next s _) (fun y v => size _ v.1) rfl
    rw [recursion]
    apply and_congr_right; intro m
    constructor
    · intro w
      by_cases h : k%2=0
      · exact h
      obtain ⟨x,f,p,z⟩ := safeOdd g s m (by omega)
      have := bd f p c
      exact False.elim (w ⟨x,p,(step _ p).mpr ⟨z,by omega⟩⟩)
    rintro e ⟨x,p,h⟩
    have := (step x p).mp h
    have := bd (size _ p) p c
    omega

def wiper (a c d : Nat) (P : Board) :=
  ∀ y, a≤y → P y → ∃ x, x<d ∧ P x ∧ ∀ z, a≤z → P z → D a c x z

theorem wipes (g : Frame a c r d) (s : Row a c d P) (z : ¬triple a P)
    (o : bot a P%2=1) (w : wiper a c d P) : ¬Loss a c (triple a) P := by
  have := g.eq; have := g.len; have := g.width; have := g.four
  have := g.even; have := g.dEven; have := g.par
  by_cases h : ∃ y, a≤y ∧ P y
  · obtain ⟨y,v,p⟩ := h
    obtain ⟨x,k,f,h⟩ := w _ v p
    have q : ∀ j, cut a c P x j → j<a := by
      intro j t
      exact Nat.lt_of_not_ge fun n => t.2 (h _ n t.1)
    have := bd (a:=a) (by omega) f c
    exact fun t => (recursion.mp t).2 ⟨x,f,(bare g (next s x) q).mpr
      ⟨mt (sameGuard g (.inl (by omega))).mp z,by omega⟩⟩
  intro l
  have := ((bare g s (fun y p => Nat.lt_of_not_ge fun n => h ⟨y,n,p⟩)).mp l).2
  omega

theorem wiper.after (w : wiper a c d P) (x) :
    wiper a c d (cut a c P x) := by
  intro y t p
  obtain ⟨q,k,f,b⟩ := w y t p.1
  exact ⟨q,k,⟨f,fun v => p.2 (D.trans v (b _ t p.1))⟩,fun z l h => b z l h.1⟩

end
end EvenH
