import WLink
namespace Current.Wide
def event (t : Nat) (d : Role) (p l r : Page) (j i : Nat) :=
    let s := p.entry i
    let w := (j >>> (112*i)) &&& 5192296858534827628530496329220095
    member l (read16 w 0) (s.step t d false (hop t false s.bad)) &&
    if d.site then
      maskRel r.mask (read16 w 2) d.later (hop t false (s.atTag d.prior)) (read16 w 3) &&
      sumRel r.plus ((w >>> 64) &&& 4294967295) (hop t true s.bad) (read16 w 3) (read16 w 6) &&
      member r (read16 w 1) (s.step t d true (read16 w 6))
    else member r (read16 w 1) (s.step t d true (hop t true s.bad))

def Section (t : Nat) (d : Role) (p l r : Page) (j a b : Nat) :=
  ∀ i, a≤i → i<b → event t d p l r j i=true

theorem small {t j a b : Nat} {d : Role} {p l r : Page}
    (ok : each (fun k => event t d p l r j (a+k)) (b-a)=true) :
    Section t d p l r j a b := by
  intro i h v
  have q := fromEach ok (i:=i-a) (by omega)
  simpa only [show a+(i-a)=i by omega] using q

theorem joined {t j a b c : Nat} {d : Role} {p l r : Page}
    (f : Section t d p l r j a b) (g : Section t d p l r j b c) :
    Section t d p l r j a c := by
  intro i h v
  by_cases k : i<b
  · exact f i h k
  exact g i (by omega) v

theorem stepSplit {t : Nat} {d : Role} {p l r : Page} {a b : Nat}
    (v : good t=true) (u : d.prior<4)
    (s : Segment t p.plus l.plus r.plus 0 p.plus.size)
    (k : masks t d p.mask l.mask r.mask a=true)
    (c : Section t d p l r b 0 p.n) : Edge t d p l r := by
  simp only [good,Bool.and_eq_true,beq_iff_eq] at v
  have h : clear t := by intro z; cases z; exact v.1.1; exact ⟨v.1.2,v.2⟩
  refine ⟨h,u,included h s,masksOk h k,?_⟩
  intro i hi
  have f := c i (Nat.zero_le i) hi
  unfold event at f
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


end Current.Wide

