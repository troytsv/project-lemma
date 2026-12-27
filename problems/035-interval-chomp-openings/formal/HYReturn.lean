import HYAnswer
namespace EvenH
open Interval Layers
open EvenBase (triple)
noncomputable section
variable {a c r d x y b i j l k t v z n : Nat} {P Q : Board}

theorem bothGone (g : Frame a c r d) (s : YField a c r d P) (v : absent a P)
    (f : soft a c r d P) :
    YField a c r d (duo a c P (a-3) (a-1)) ∧ soft a c r d (duo a c P (a-3) (a-1)) := by
  have := g.eq; have := g.len; have := g.width; have := g.four
  have := g.even; have := g.dEven; have := g.par
  let Q := duo a c P (a-3) (a-1)
  have b (j) (e : j<a) : T a Q j ↔ T a P j := by
    refine ⟨fun p=>p.1.1,fun p=>?_⟩
    have h := s.lid j e p
    have n : j≠a-3 := fun t=>v.1 (t ▸ p)
    exact ⟨⟨p,by unfold D; omega⟩,by unfold D; omega⟩
  have top (y) (l : 2*a≤y) : ¬Q y := fun p=>v.2 y l p.1.1
  have miss : ¬T a Q (a-3) := fun p=>v.1 p.1.1
  constructor
  · refine ⟨next (next s.row _) _,?_,fun p=>s.gone p.1.1,
      iff_of_false (fun p=>p.1.2 (.inl rfl)) (fun p=>p.2 (.inl rfl)),
      fun j l p=>s.lid j l p.1.1,fun z l p=>s.roof z l p.1.1,fun _=>⟨miss,top⟩⟩
    intro i h; exact ⟨⟨s.core _ h,by unfold D; omega⟩,by unfold D; omega⟩
  refine ⟨?_,?_,sameB g f.2.2.1 b,.inl miss⟩
  · unfold bs
    rw [popEq (Q:=T a P) (fun j _ u=>b j u)]; exact f.1
  unfold cs; rw [pop0 (by intro j _ _; exact top _ (by omega))]

def testsY (a c r d : Nat) (P : Board) :=
  (Loss a c (triple a) P → bs a P 0 a%2=0 ∧ cs a P 0 a%2=0) ∧
  (soft a c r d P → Loss a c (triple a) P)

theorem highBreak (_g : Frame a c r d) (s : YField a c r d P) (f : soft a c r d P)
    (h : a≤x) (p : P x) (result : testsY a c r d (cut a c P x)) :
    ¬Loss a c (triple a) (cut a c P x) := by
  intro w
  have t := result.1 w
  have := f.1; have := f.2.1; have := s.bound x p
  by_cases z : 2*a≤x
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le z
    have := changeC (c:=c) (a:=a) (P:=P) (x:=j) (by omega) p
    omega
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
  have := dropB (c:=c) (a:=a) (P:=P) (x:=j) (by omega) p
  omega

theorem playY (g : Frame a c r d) (hc : 6≤c) (s : YField a c r d P) :
    testsY a c r d P := by
  induction e : count P (3*a) using Nat.strongRecOn generalizing P with
  | ind k ih =>
    have step (x) (v : a≤x) (p : P x) : testsY a c r d (cut a c P x) :=
      ih _ (e ▸ dropSize a c p _ (s.bound x p)) (s.stay g v) rfl
    constructor
    · intro w
      have q := (recursion.mp w).2
      have z : calm a r d P := fun i l h=> q ⟨_,(Arc.test g (s.arc g) l).mpr h⟩
      have no (y) (l : a≤y) (p : P y) (f : soft a c r d (cut a c P y)) : False :=
        q ⟨y,p,(step y l p).2 f⟩
      by_cases b : bs a P 0 a%2=0
      · by_cases u : cs a P 0 a%2=0
        · exact ⟨b,u⟩
        obtain ⟨y,l,p,f⟩ := repairC g s z b (by omega)
        exact False.elim (no y l p f)
      obtain ⟨y,l,p,f⟩ := repairB g s z (by omega)
      exact False.elim (no y l p f)
    intro f
    refine recursion.mpr ⟨(s.arc g).guard,?_⟩
    rintro ⟨x,p,w⟩
    by_cases h : a≤x
    · exact highBreak g s f h p (step x h p) w
    have l := s.row.1 x p; unfold deck hole at l
    by_cases u : x<d
    · exact f.2.2.1 x u ((Arc.test g (s.arc g) u).mp ⟨p,w⟩)
    have := g.width; have := g.four
    have n : x≠a-2 := fun t=>s.gone (t ▸ p)
    by_cases hx : x=a-3
    · subst x
      by_cases v : absent a P
      · have t := bothGone g s v f
        have l : cut a c P (a-3) (a-1) := ⟨s.tie.mp p,by unfold D; omega⟩
        have r1 := dropSize a c p _ (show a-3<3*a by omega)
        have r2 := dropSize a c l _ (show a-1<3*a by omega)
        exact (recursion.mp w).2 ⟨_,l,(ih _ (show count (duo a c P (a-3) (a-1)) (3*a)<k by
          unfold duo; omega) t.1 rfl).2 t.2⟩
      exact answerX g hc s p f.2.2.2 v w
    have kx : x=a-1 := by omega
    subst x
    exact (recursion.mp w).1 ⟨fun z => z.2 (.inl rfl),
      iff_of_true ⟨s.tie.mpr p,by unfold D; omega⟩ (fun z=>s.gone z.1)⟩

end
end EvenH
