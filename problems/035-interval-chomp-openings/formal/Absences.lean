import ExtraPoint
namespace Layers
open Interval
noncomputable section
variable {a c r x y v w t j b i k n : Nat} {P Q : Board}

variable {m : Nat}
def missing (l u : Nat) : List Nat → Nat
  | [] => 0
  | t::ts => inBand l u t + missing l u ts

theorem score {l u : Nat} (_h : l≤u) (L : List Nat) (d : L.Nodup) :
    pop (fun i => i∉L) l u+missing l u L=u-l := by
  induction L with
  | nil =>
    rw [missing,popfull (by intro i _ _; simp),Nat.add_zero]
  | cons t ts ih =>
    obtain ⟨v,b⟩ := List.nodup_cons.mp d
    have := ih b
    rw [missing,←Nat.add_assoc]
    by_cases k : l≤t ∧ t<u
    · have f := popDrop (P:=fun i => i∉ts) (Q:=fun i => i∉t::ts) k.1 k.2 v
        (by intro j _ _; simp [and_comm])
      rw [inBand,ite_eq_left k,f]
      exact this
    have g : pop (fun i => i∉t::ts) l u=pop (fun i => i∉ts) l u := by
      apply popEq; intro i w g
      have : i≠t := by omega
      simp [this]
    rw [inBand,ite_eq_right k,g,Nat.add_zero]
    exact this

theorem tally {l u : Nat} (h : l≤u) (L : List Nat) (d : L.Nodup)
    (g : ∀ i, l≤i → i<u → (P i ↔ i∉L)) :
    pop P l u+missing l u L=u-l := by
  rw [popEq (Q:=fun i => i∉L) g]
  exact score h L d

structure Book (a c r m : Nat) (L : List Nat) (P : Board) : Prop extends Deck a c r m P where
  diff : L.Nodup
  list : ∀ j, j<a → (T a P j ↔ j∉L)

variable {L : List Nat}

theorem Book.count (s : Book a c r m L P) {l u : Nat} (k : l≤u) (v : u≤a) :
    pop (T a P) l u + missing l u L=u-l :=
  tally k L s.diff (fun i _ h => s.list i (by omega))

theorem Book.left (s : Book a c r m L P) (h : x≤a) :
    left a P x+missing 0 x L=x := by
  rw [Layers.left,s.count (Nat.zero_le _) h,Nat.sub_zero]

theorem Book.right (s : Book a c r m L P) (h : x≤m) :
    right a r P x+missing (r+x) a L=m-x := by
  have := s.length
  rw [Layers.right,s.count (by omega) (by omega)]
  omega

theorem Book.middleFee (s : Book a c r m L P) (b : w≤m) (l : missing m r L < w) :
    fee a r m w P := by
  have := s.away; have := s.length; have := s.size
  have := s.count (l:=m) (u:=r) (by omega) (by omega)
  have := popLe (l:=w) (u:=m) (P:=T a P)
  unfold fee centers
  omega

theorem Book.paid (s : Book a c r m L P) (l : missing m r L < m) :
    0<centers a m r P := by
  have := s.away; have := s.length
  have := s.count (l:=m) (u:=r) (by omega) (by omega)
  unfold centers; omega

theorem Book.back (s : Book a c r m L P) (z : ∀ i, top a P i → i<m)
    (l : missing m r L < m) : transverse a r m P := by
  have := s.away; have := s.length
  have := s.count (l:=m) (u:=r) (by omega) (by omega)
  exact .inr ⟨z,by unfold centers; omega⟩

theorem Book.many (s : Book a c r m L P) (l : missing 0 a L+4<a) :
    4<totalB a P := by
  have := s.left (Nat.le_refl a)
  unfold Layers.left at this; unfold totalB; omega

theorem Book.more (s : Book a c r m L P) (u : i<a) (v : j<a)
    (p : T a P i) (q : T a P j) (d : i≠j) :
    Book a c r m (i::j::L) (duo a c P (a+i) (a+j)) := by
  refine ⟨s.pairB u v p q d,?_,?_⟩
  · simp [List.nodup_cons,d,(s.list _ u).mp p,(s.list _ v).mp q,s.diff]
  intro b l
  rw [Tpair u v l,s.list _ l]
  simp only [List.mem_cons,not_or]
  exact and_comm.trans and_assoc
end
end Layers
