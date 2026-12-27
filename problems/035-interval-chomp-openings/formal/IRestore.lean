import IPeak
namespace Isle
open Interval Layers EvenH
noncomputable section
variable {a c r d x y b i j l k t v z n m s q u w p : Nat} {P Q : Board}

theorem Peak.next (g : Shape a c r d m) (f : Peak a c r d b P)
    (h : 0<x) (u : x<m+1-b) : Peak a c r d b (cut a c P x) := by
  have := g.eq; have := g.len; have := g.wideI; have := g.big
  have := g.even; have := g.par; have := g.step
  have z := f.kind
  exact ⟨f.row.next _,z,⟨f.top,by unfold D; omega⟩,
    fun j y p=>f.cap _ y p.1,fun t=>f.endPt t.1,⟨f.pair,by unfold D; omega⟩⟩

/-- When the bottom count is even a single lower move can leave only the
    highest point to the right of the independent two-point chain. -/
theorem Peak.restore (g : Shape a c r d m) (f : Peak a c r d b P) (e : bot a P%2=0) :
    ∃ x, P x ∧ Link a c r d b (cut a c P x) := by
  have := g.eq; have := g.len; have := g.wideI; have := g.big
  have := g.even; have := g.par; have := g.step
  have h := f.kind
  obtain ⟨x,l,u,p,key⟩ : ∃ x, 0<x ∧ x<m+1-b ∧ P x ∧ (x=m-b ∨ ¬P (m-b)) := by
    by_cases v : P (m-b)
    · exact ⟨m-b,by omega,by omega,v,.inl rfl⟩
    obtain ⟨x,l,u,p⟩ := f.lower g e
    exact ⟨x,l,u,p,.inr v⟩
  have w := f.next g l u
  refine ⟨x,p,w,?_,by have := bd (a:=a) (by omega) p c; omega⟩
  have y : tc a (cut a c P x)=1 := by
    refine popSingle (by omega) (by omega) w.top ?_
    intro j v t q
    have g1 := w.cap _ v q
    by_cases k : j=2*a-b
    · exact k
    have d1 : D a c (m-b) j := by unfold D; omega
    rcases key with rfl|key
    · exact False.elim (q.2 d1)
    exact False.elim (key (f.row.2.2 _ q.1 _ (.inl (by omega)) d1))
  omega

theorem Link.fall (g : Shape a c r d m) (f : Link a c r d b P)
    (l : 0<x) (h : x<a) (p : P x) (o : tc a (cut a c P x)%2=1) :
    Peak a c r d b (cut a c P x) := by
  have := g.eq; have := g.len; have := g.wideI; have := g.big
  have := g.even; have := g.par; have := g.step
  have k := f.kind
  have t := f.row.1 _ p; unfold hole at t
  by_cases v : x=a-1
  · have e : b=1 := f.endPt (v ▸ p)
    have w : tc a (cut a c P x)+1=tc a P := by
      apply popDrop (by omega) (by omega) f.top
      intro j w u; exact and_congr_right fun _=>by unfold D; omega
    have := f.odd; omega
  obtain ⟨z,u,q,j⟩ := popPoint (show tc a (cut a c P x)≠0 by omega)
  have := f.cap _ u j.1; have := j.2; unfold D at this
  exact f.toPeak.next g l (by omega)
end
end Isle
