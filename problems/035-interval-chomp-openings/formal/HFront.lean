import HTwo
namespace EvenH
open Interval Layers
open EvenBase (triple)
noncomputable section
variable {a c r d x y b i j l k t v z n : Nat} {P Q : Board}
variable {m s q : Nat}

structure FieldG (a c r d m s : Nat) : Prop extends Frame a c r d where
  big : 8≤c
  step : m+1=c
  room : 2*m≤d
  zone : s+2=d

theorem FieldG.width4 (g : FieldG a c r d m s) : 4*c≤a+4 := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  omega

def Hwin (a c : Nat) (P : Board) := ∃ x, x<a ∧ goodAt a c (triple a) P x
def winRule (a r d m : Nat) (P : Board) (x : Nat) :=
  (x=a-2 ∧ bs a P 0 (a-2)%2=0 ∧ cs a P (r-2) (a-2)%2=0) ∨
  (m≤x ∧ x<d ∧ bs a P 0 x%2=0 ∧ cs a P (x-m) x%2=0)

structure Seen (a c r d m : Nat) (P : Board) : Prop where
  front : Ready a c d P
  edge : ∀ j, r≤j → j<a → T a P j
  start : ∀ j, j<m → T a P j
  pairs : ∀ i, i<m → i%2=0 → cs a P 0 i%2=0

theorem Seen.test (g : FieldG a c r d m s) (k : Seen a c r d m P) (h : x<a) :
    goodAt a c (triple a) P x ↔ winRule a r d m P x := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  by_cases y : x=a-2
  · subst x
    rw [yMove g.toFrame (by omega) k.front (k.start _ (by omega))
      (fun j l u=>k.edge _ l (by omega)),winRule,and_iff_right rfl,
      or_iff_left (by rintro ⟨_,j,_⟩; omega)]
  by_cases l : m≤x ∧ x<d
  · rw [late g.toFrame k.front (by omega) l.2,show x+1-c=x-m by omega,winRule,
      or_iff_right (fun h=>y h.1),and_iff_right l.1,and_iff_right l.2]
  refine iff_of_false ?_ (fun w=>w.elim (fun q=>y q.1) (fun q=>l ⟨q.1,q.2.1⟩))
  intro p
  have u := k.front.1 _ p.1; unfold deck hole at u
  by_cases z : x=0
  · subst x
    have v := (zero g.toFrame k.front).mp p
    unfold bs at v; rw [popfull k.edge] at v; omega
  by_cases t : x<d
  · exact shortFail g.toFrame g.width4 k.front (by omega) (by omega)
      (fun j v=>k.start j (by omega)) (fun j v b=>k.edge j (by omega) b)
      (k.pairs x (by omega)) p
  have o : x=a-3 ∨ x=a-1 := by omega
  have w := (endPair g.toFrame k.front (x:=x) (i:=1)
    (by omega) h (by omega) (by omega) (by omega) (fun j v=>k.start _ (by omega))
    (fun j v u=>k.edge _ (by omega) (by omega))).1
  exact (recursion.mp p.2).2 ⟨_,w⟩

theorem Seen.noA (g : FieldG a c r d m s) (k : Seen a c r d m P)
    (one : bs a P 0 (a-2)%2=1 ∨ cs a P (r-2) (a-2)%2=1)
    (two : ∀ x, m≤x → x<d → bs a P 0 x%2=0 → cs a P (x-m) x%2=1) : ¬Hwin a c P := by
  rintro ⟨x,h,p⟩
  rcases (k.test g h).mp p with ⟨_,o,t⟩|⟨u,v,o,t⟩
  · omega
  have := two _ u v o; omega

end
end EvenH
