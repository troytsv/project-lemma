import LowReply
namespace Layers
open Interval
noncomputable section
variable {a c r x y v w t j b i k n : Nat} {P Q : Board}

variable {m l u : Nat}
theorem Tpair (h : i<a) (k : j<a) (v : b<a) :
    T a (duo a c P (a+i) (a+j)) b ↔ T a P b ∧ b≠i ∧ b≠j := by
  unfold duo
  rw [topMove k v,topMove h v,and_assoc]

theorem keepPop (h : u≤a) (p : i<a) (e : i<l ∨ u≤i) :
    pop (T a (cut a c P (a+i))) l u=pop (T a P) l u := by
  apply popEq; intro b k v
  rw [topMove p (by omega)]
  exact and_iff_left (by omega)

theorem keepBoth (h : u≤a) (p : i<a) (q : j<a)
    (e : i<l ∨ u≤i) (f : j<l ∨ u≤j) :
    pop (T a (duo a c P (a+i) (a+j))) l u=pop (T a P) l u := by
  unfold duo
  rw [keepPop h q f,keepPop h p e]

theorem losePop (h : u≤a) (p : T a P i) (b : l≤i) (v : i<u) :
    pop (T a (cut a c P (a+i))) l u+1=pop (T a P) l u :=
  popDrop b v p (fun _ _ u => topMove (by omega) (by omega))

theorem loseBoth (h : u≤a) (p : T a P i) (b : l≤i) (v : i<u)
    (q : T a P j) (e : l≤j) (f : j<u) (d : i≠j) :
    pop (T a (duo a c P (a+i) (a+j))) l u+2=pop (T a P) l u := by
  unfold duo
  have g : T a (cut a c P (a+i)) j := (topMove (by omega) (by omega)).mpr ⟨q,Ne.symm d⟩
  have := losePop (c:=c) h p b v
  have := losePop (c:=c) h g e f
  omega

theorem secondPop {B : Board} (n : 2≤pop B l u) (b : l≤j) (d : j<u) (p : B j) :
    ∃ i, l≤i ∧ i<u ∧ B i ∧ i≠j := by
  apply Classical.byContradiction
  intro k
  have := popSingle b d p (fun i e f q => Classical.byContradiction fun w => k ⟨i,e,f,q,w⟩)
  omega

theorem farHit (s : Params a c r m) (h : x≤r) (u : x<a) (p : P x) (g : Field a c r P)
    (e : pair a r P x) (f : T a P 0) (w : bot a P%2=0) :
    Loss a c off (cut a c P x) := by
  have := s.even
  have := s.pos
  exact (testA g h u p).mpr (.inr ⟨e,0,⟨by omega,f,by intro i k; omega⟩,by omega⟩)

theorem Base.hit (s : Base a c r m P) (n : endRow a P) (h : x≤r)
    (e : pair a r P x) (f : T a P 0) :
    Loss a c off (cut a c P x) := by
  have u := Nat.lt_of_le_of_lt h s.rd
  exact farHit s.toParams h u (s.floor x u) (s.field n) e f (by rw [s.down,s.a0])

theorem Params.posA (s : Params a c r m) : 0<a := Nat.lt_trans s.pos s.rd

theorem Base.no0 (s : Base a c r m P) : endRow a (cut a c P (a+0)) :=
  fun _ p => Nat.not_lt_zero _ (cutB s.toCeiling s.posA p)

theorem Deck.zero (s : Deck a c r m P) (h : T a P 0) :
    losesAfter a c P (a+0) :=
  s.full0 h s.posA s.no0 s.par

theorem Deck.zeroPair (s : Deck a c r m P) (u : i<a) (p : T a P i) (e : 0<i)
    (b : T a P 0) (g : ∀ j, first a r (duo a c P (a+i) (a+0)) j → j%2=1) :
    losesAfter a c P (a+i) := by
  have f := s.pairB u s.posA p b (by omega)
  have w : endRow a (duo a c P (a+i) (a+0)) := (s.up (x:=a+i) (by omega)).no0
  exact answer ((topMove u s.posA).mpr ⟨b,by omega⟩) (f.oddMin w g)

theorem Deck.oddReply (s : Deck a c r m P) (u : i<a) (p : T a P i) (e : 0<i)
    (b : T a P 0) (_l : 0<j) (k : j<r) (g : j%2=1) (t : T a P j) (d : j≠i)
    (min : ∀ z, 0<z → z<j → ¬T a P z) :
    losesAfter a c P (a+i) := by
  have := s.rd
  apply s.zeroPair u p e b
  intro z w
  have := w.le ((Tpair u s.posA (by omega)).mpr ⟨t,d,by omega⟩)
  obtain ⟨v,_,h⟩ := (Tpair u s.posA (by omega)).mp w.2.1
  have : j≤z := Nat.le_of_not_gt fun q => min _ (by omega) q v
  omega
theorem pair.ext (s : Params a c r m) (_u : x≤r) (e : pair a r P x) :
    0<x ∧ x<m := by
  obtain ⟨g,h⟩ := e
  obtain ⟨i,l,w,_⟩ := popPoint (show left a P x≠0 by omega)
  obtain ⟨j,v,f,_⟩ := popPoint (show right a r P x≠0 by omega)
  have := s.length; omega

theorem pair.onTop (e : pair a r P x) (u : x≤a) (c j : Nat) :
    pair a r (cut a c P (2*a+j)) x := by
  unfold pair left right at *
  rw [popEq (Q:=T a P) (l:=0) (r:=x) (fun _ _ k => (keepAB a c j P).2 _ (by omega)),
    popEq (Q:=T a P) (l:=r+x) (r:=a) (fun _ _ k => (keepAB a c j P).2 _ k)]
  exact e

end
end Layers
