import HY
namespace EvenH
open Interval Layers
open EvenBase (triple)
noncomputable section
variable {a c r d x y b i j l k t v z n : Nat} {P Q : Board}

/-- The three groups left by an early ordinary move. -/
structure Band (a c r d i : Nat) (P : Board) : Prop where
  row : Row a c d P
  two : 2≤i
  early : i<c-1
  keep : ∀ x, x<a → x≠i → deck a d x → P x
  gap : ¬P i
  level : bot a P%2=0
  ends : ∀ j, j<a → T a P j → j<i ∨ r+i≤j
  cap : ∀ z, P z → z<2*a+i

def fullBand (a r i : Nat) (P : Board) :=
  left a P i%2=0 ∧ right a r P i%2=0 ∧ cs a P 0 i%2=0

theorem shortBand (g : Frame a c r d) (f : Ready a c d P) (l : 2≤i) (u : i<c-1) :
    Band a c r d i (cut a c P i) := by
  have := g.eq; have := g.len; have := g.width; have := g.four
  have := g.even; have := g.dEven; have := g.par
  refine ⟨next f.row i,l,u,fun x h v p=> (hkeep (by omega) h).mpr ⟨f.2.1 _ h p,v⟩,
    fun w=>w.2 (.inl rfl),(ordinary g f (by omega : i<d)).2.1,?_,?_⟩
  · intro j h p; have := p.2; unfold D at this; omega
  intro z v; have := v.2; unfold D at this; omega

theorem Band.above (s : Band a c r d i P) (h : a≤x) : Band a c r d i (cut a c P x) := by
  refine ⟨next s.row x,s.two,s.early,fun y k v q=>(before (by omega)).mpr (s.keep _ k v q),
    fun w=>s.gap w.1,?_,fun j u p=>s.ends j u p.1,fun z p=>s.cap _ p.1⟩
  rw [show bot a (cut a c P x)=bot a P from popEq (fun z _ v=>before (by omega))]
  exact s.level

theorem Band.edge (s : Band a c r d i P) (g : Frame a c r d) (l : a-3≤x) (u : x<a) :
    P x := by
  have := g.eq; have := g.len; have := g.width; have := g.four
  have := g.even; have := g.dEven; have := g.par
  have := s.early; exact s.keep x u (by omega) (.inr l)

theorem Band.shut (s : Band a c r d i P) (g : Frame a c r d) : ¬triple a P := by
  have := g.four; have := g.width
  exact fun h=>h.1 (s.edge g (by omega) (by omega))

theorem Band.one (s : Band a c r d i P) (g : Frame a c r d) (x : Nat) :
    ¬triple a (cut a c P x) := by
  have := g.four; have := g.width
  intro t
  have k (j) (v : 1≤j) (w : j≤3) (n : x≠a-j) : cut a c P x (a-j) :=
    ⟨s.edge g (by omega) (by omega),by unfold D; omega⟩
  have u : x=a-1 := Classical.byContradiction fun e=>t.1 (k _ (by omega) (by omega) e)
  exact t.2.mp (k _ (by omega) (by omega) (by omega)) (k _ (by omega) (by omega) (by omega))

theorem Band.slot (s : Band a c r d i P) (_g : Frame a c r d) (l : a≤x) (p : P x) :
    x<a+i ∨ a+r+i≤x ∧ x<2*a ∨ 2*a≤x ∧ x<2*a+i := by
  by_cases e : 2*a≤x
  · exact .inr (.inr ⟨e,s.cap x p⟩)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le l
  have := s.ends j (by omega) p; omega

end
end EvenH
