module

public import Lemma027.Swaps

@[expose] public section

namespace SmallSeven.Machine

theorem rowZero {p} (hp : p < 32768) : row p 0 = p := by
  apply numBits (rowSmall _ _) hp
  intro j hj; rw [rowBit _ _ hj]; simp

def change (a b p : Nat) := row (exch p (stripe <<< a) (b-a)) 0

theorem changeBit {a b p j : Nat} (ab : a < b) (hb : b < 15) (hp : p < 32768) (hj : j < 15) :
    (change a b p).testBit j = p.testBit (flip a b j) := by
  rw [change,movedCol _ ab hb (by decide) hj,rowZero hp]

theorem changeCount {a b p : Nat} (ab : a < b) (hb : b < 15) (hp : p < 32768) :
    count (change a b p) = count p := by
  unfold count; rw [← tFlip (Nat.lt_trans ab hb) hb (bit p)]
  apply tExt
  intro i hi; unfold bit; rw [changeBit ab hb hp hi]

theorem changeMeet {a b p q} (ab : a < b) (hb : b < 15) (hp : p < 32768) (hq : q < 32768) :
    meet (change a b p) (change a b q) = meet p q := by
  unfold meet count; rw [← tFlip (Nat.lt_trans ab hb) hb (bit (p &&& q))]
  apply tExt
  intro i hi
  unfold bit
  rw [Nat.testBit_and,Nat.testBit_and,changeBit ab hb hp hi,changeBit ab hb hq hi]

theorem Good.cols {X a b} (g : Good X) (ab : a < b) (hb : b < 15) :
    Good (fun i => change a b (X i)) where
  bound := fun _ _ => rowSmall _ _
  min i hi := by rw [changeCount ab hb (g.bound i hi)]; exact g.min i hi
  pair i hi j hj := by rw [changeMeet ab hb (g.bound i hi) (g.bound j hj)]; exact g.pair i hi j hj
  cap j hj := by
    rw [← g.cap (flip a b j) (flip_lt (Nat.lt_trans ab hb) hb hj)]
    apply tExt
    intro i hi
    unfold bit; rw [changeBit ab hb (g.bound i hi) hj]

theorem Good.rows {X a b} (g : Good X) (ha : a < 23) (hb : b < 23) :
    Good (fun i => X (flip a b i)) where
  bound _ hi := g.bound _ (flip_lt ha hb hi)
  min _ hi := g.min _ (flip_lt ha hb hi)
  pair _ hi _ hj := g.pair _ (flip_lt ha hb hi) _ (flip_lt ha hb hj)
  cap j hj := (tFlip ha hb (fun i => bit (X i) j)).trans (g.cap j hj)

theorem Live.rowSwap {n w a b} (l : Live n w) (ab : a < b) (hb : b < n) :
    Live n (exch w (32767 <<< (16*a)) (16*(b-a))) := by
  obtain ⟨le,X,g,h⟩ := l
  refine ⟨le,_,g.rows (a:=a) (b:=b) (by omega) (by omega),?_⟩
  intro i hi
  rw [movedRow w ab]
  exact h _ (flip_lt (Nat.lt_trans ab hb) hb hi)

theorem Live.colSwap {n w a b} (l : Live n w) (ab : a < b) (hb : b < 15) :
    Live n (exch w (stripe <<< a) (b-a)) := by
  obtain ⟨le,X,g,h⟩ := l
  refine ⟨le,_,g.cols ab hb,?_⟩
  intro i hi
  have hi' : i < 23 := by omega
  constructor
  · apply numBits (x:= change a b (X i)) (rowSmall _ _) (rowSmall _ _)
    intro j hj
    rw [changeBit ab hb (g.bound i hi') hj,movedCol w ab hb hi' hj,(h i hi).1]
  rw [changeCount ab hb (g.bound i hi')]
  exact (h i hi).2

theorem Live.swap {n w} (l : Live n w) (step : Nat) : Live n (Machine.swap n w step) := by
  unfold Machine.swap
  dsimp only
  split
  next ab =>
    split
    · split
      · exact l.rowSwap ab (by assumption)
      exact l
    split
    · exact l.colSwap ab (by assumption)
    exact l
  exact l

theorem Live.shuffle {n w} (l : Live n w) (k s : Nat) :
    Live n (Machine.shuffle n k w s) := by
  induction k generalizing w s with
  | zero => exact l
  | succ k ih =>
    rw [Machine.shuffle]
    split
    · exact l
    exact ih (l.swap _) _

theorem push_low {n w p i} (hi : i < n) : row (push n w p) i = row w i := by
  apply numBits (rowSmall _ _) (rowSmall _ _)
  intro j hj
  rw [rowBit _ _ hj,rowBit _ _ hj,push,Nat.testBit_or,Nat.shiftLeft_eq 1 _,Nat.one_mul,
      Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]
  simp [show 16*i+j < 16*n by omega, show ¬16*i+j ≥ 16*n by omega]

theorem push_end {n w p} (hp : p < 32768) : row (push n w p) n = p := by
  apply numBits (rowSmall _ _) hp
  intro j hj
  rw [rowBit _ _ hj,push,Nat.testBit_or,Nat.shiftLeft_eq 1 _,Nat.one_mul,
      Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]
  simp [show ¬ 16*n+j < 16*n by omega]

theorem extend {X n w} (g : Good X) (lt : n < 23) (h : Matches X n w)
    (lo : count (X n) = 4) : Live (n+1) (push n w (X n)) := by
  refine ⟨lt,X,g,?_⟩
  intro i hi
  by_cases e : i = n
  · subst i; exact ⟨(push_end (g.bound n lt)).symm,lo⟩
  rw [push_low (by omega)]
  exact h i (by omega)

end SmallSeven.Machine
