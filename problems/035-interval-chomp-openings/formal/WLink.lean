import WCarry
namespace Current.Wide
structure Edge (t : Nat) (d : Role) (p l r : Page) : Prop where
  stable : clear t
  bound : d.prior<4
  merge : Includes t p.plus l.plus r.plus
  skip : Masks t d p.mask l.mask r.mask
  play : ∀ i, i<p.n →
    let s := p.entry i
    reaches l (s.step t d false (hop t false s.bad)) ∧
    if d.site then
      ∃ k x j z, maskRel r.mask k d.later (hop t false (s.atTag d.prior)) x = true ∧
        sumRel r.plus j (hop t true s.bad) x z=true ∧
        reaches r (s.step t d true z)
    else reaches r (s.step t d true (hop t true s.bad))

def good (t : Nat) := hop t false 0==0 && hop t false 1==1 && hop t true 0==0 && hop t true 1==1

theorem stepOk {t : Nat} {d : Role} {p l r : Page} {a b : Nat}
    (v : good t=true) (u : d.prior<4)
    (s : Segment t p.plus l.plus r.plus 0 p.plus.size)
    (k : masks t d p.mask l.mask r.mask a=true)
    (c : carry t d p l r b=true) : Edge t d p l r := by
  simp only [good,Bool.and_eq_true,beq_iff_eq] at v
  have h : clear t := by intro z; cases z; exact v.1.1; exact ⟨v.1.2,v.2⟩
  refine ⟨h,u,included h s,masksOk h k,?_⟩
  intro i hi
  have f := fromEach c hi
  dsimp only at f ⊢
  rw [Bool.and_eq_true] at f
  refine ⟨reached f.1,?_⟩
  by_cases g : d.site=true
  · simp only [g,↓reduceIte] at f ⊢
    have y := f.2
    rw [Bool.and_eq_true,Bool.and_eq_true] at y
    exact ⟨_,_,_,_,y.1.1,y.1.2,reached y.2⟩
  simp only [g] at f ⊢
  exact reached f.2

def final (p : Page) :=
  p.plus.size==0 && p.mask.size==0 &&
  each (fun i=> (p.entry i).bad==0 && (p.entry i).main==1) p.n
end Current.Wide

