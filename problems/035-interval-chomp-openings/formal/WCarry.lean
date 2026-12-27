import WJoin
namespace Current.Wide
structure Page where
  plus : Blocks
  mask : Rows
  n : Nat
  table : Nat

structure Keys where
  bad : Nat
  main : Nat
  a : Nat
  b : Nat
  c : Nat
deriving DecidableEq

def Page.entry (p : Page) (i : Nat) : Keys :=
  let v := (p.table >>> (80*i)) &&& 1208925819614629174706175
  ⟨read16 v 0, read16 v 1, read16 v 2, read16 v 3, read16 v 4⟩

def member (p : Page) (i : Nat) (s : Keys) :=
  if i<p.n then
    let y := p.entry i
    s.bad==y.bad && s.main==y.main && s.a==y.a && s.b==y.b && s.c==y.c
  else s.bad==1 && s.main==0

def reaches (p : Page) (s : Keys) :=
  (s.bad=1 ∧ s.main=0) ∨ ∃ i, i<p.n ∧ p.entry i=s

theorem reached {p : Page} {s : Keys} {i : Nat} (f : member p i s=true) :
    reaches p s := by
  unfold member at f; split at f
  · next h =>
      dsimp only at f
      simp only [Bool.and_eq_true,beq_iff_eq] at f
      exact .inr ⟨i,h,by change Keys.mk (p.entry i).bad (p.entry i).main (p.entry i).a (p.entry i).b (p.entry i).c=s; rw [←f.2,←f.1.2,←f.1.1.2,←f.1.1.1.2,←f.1.1.1.1]⟩
  simp only [Bool.and_eq_true,beq_iff_eq] at f; exact .inl f

def Keys.atTag (s : Keys) (e : Nat) : Nat :=
  if e=0 then s.main else if e=1 then s.a else if e=2 then s.b else s.c

def Keys.step (s : Keys) (t : Nat) (d : Role) (h : Bool) (z : Nat) : Keys :=
  ⟨z,hop t h s.main,hop t (h && !(d.back 1)) s.a,hop t (h && !(d.back 2)) s.b,hop t (h && !(d.back 3)) s.c⟩

theorem stepTag {s : Keys} {t e z : Nat} {d : Role} {h : Bool} (v : e<4) :
    (s.step t d h z).atTag e=hop t (h && !(d.back e)) (s.atTag e) := by
  have : e=0 ∨ e=1 ∨ e=2 ∨ e=3 := by omega
  rcases this with rfl|rfl|rfl|rfl <;> simp [Keys.step,Keys.atTag,Role.back]

def carry (t : Nat) (d : Role) (p l r : Page) (j : Nat) :=
  each (fun i =>
    let s := p.entry i
    let w := (j >>> (112*i)) &&& 5192296858534827628530496329220095
    member l (read16 w 0) (s.step t d false (hop t false s.bad)) &&
    if d.site then
      maskRel r.mask (read16 w 2) d.later (hop t false (s.atTag d.prior)) (read16 w 3) &&
      sumRel r.plus ((w >>> 64) &&& 4294967295) (hop t true s.bad) (read16 w 3) (read16 w 6) &&
      member r (read16 w 1) (s.step t d true (read16 w 6))
    else member r (read16 w 1) (s.step t d true (hop t true s.bad))) p.n
end Current.Wide

