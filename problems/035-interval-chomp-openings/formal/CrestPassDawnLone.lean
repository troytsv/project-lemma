import CrestPassDawnRead
namespace Screen.DuoPass.FifthHigh
open Interval Layers Current.Wide.Arch
noncomputable section
variable {a c r m i b j x y k u v : Nat} {P : Board}
set_option maxHeartbeats 1500000
open Current.Wide.Arch.CrestPass
open Screen.Coast
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
open Screen.Coast.Narrow
set_option maxRecDepth 5000
namespace Dawn

variable {p : Joint}

theorem enter (g : p ∈ glyphs) (q : p.h=false)
    (e : x%2=gap p%2) : (stride solid p 200,x%2) ∈ sink true := by
  rw [e]
  simp [glyphs] at g
  rcases g with rfl|rfl|rfl|rfl <;> first|contradiction|decide +kernel

theorem light (n : Nat) (l : 4≤i) (u : i≤3+2*n) (e : i%2=0)
    (f : joint a k P i ∈ glyphs) (p : (joint a k P i).h=false)
    (high : ∀ j, i<j → j≤3+2*n → joint a k P j=solid)
    (low : ∀ j, 1≤j → j<i → joint a k P j ∈ restricted true)
    (r : rem a k P i%2=0) :
    CrestRead.inside (joint a k P) right n 200 = 1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [CrestRead.inside,high _ (by omega) (by omega)]
    by_cases b : i=3+2*n+1
    · subst i
      refine read n (fun t l u=>low _ l (by omega)) (enter f p ?_)
      unfold rem at r ⊢
      rw [Trio.next _ _ _ (by omega)] at r;omega
    rw [high _ (by omega) (by omega),show stride solid solid 200=200 by decide +kernel]
    exact ih (by omega) (fun j l u=>high _ l (by omega))

theorem lone (sz : Bounds a c k m) (f : Room a c (3*a) P) (q0 : P (3*a))
    (cap : ∀ t, P t → t<4*a) (low : hs a P%2=0)
    (l : 4≤i) (t : i≤m) (e : i%2=0)
    (after : ∀ j, i<j → j<a → (P (3*a+j) ↔ j≠k+i))
    (hh : ∀ j, 1≤j → j<i → P (3*a+(k+j))) :
    Loss a c off P := by
  have :=sz.sum;have :=sz.offset;have :=sz.w;have :=sz.l;have :=sz.e
  have v : pop (CrestPass.hole a P) (m+1) (k+1)=0 := by
    apply pop0;intro j lo hi p;exact p ((after j (by omega) (by omega)).mpr (by omega))
  by_cases b : i=m
  · refine Narrow.bare sz f q0 (fun _ p=>Nat.le_of_lt (cap _ p))
      (.inr (iff_of_false (fun p=>Nat.lt_irrefl _ (cap _ p)) ?_)) low (by omega)
    rw [Nat.add_assoc,after _ (by omega) (by omega)];omega
  refine readBoard sz.toSize sz.e (by omega) f q0 (fun _ p=>Nat.le_of_lt (cap _ p)) (by omega) ?_
  intro n s eq z g
  rw [v] at z;simp [rim] at z;subst s
  have full (j) (w : i<j) (r : j≤m) : joint a k P j = solid := by
    rw [joint,Nat.add_assoc (3*a) k,onB.mpr ((after j w (by omega)).mpr (by omega)),
      onB.mpr (f.haveAt (2*a+j) (by omega) (by omega)),
      onB.mpr ((after (k+j) (by omega) (by omega)).mpr (by omega)),
      onB.mpr (f.haveAt (2*a+k+j) (by omega) (by omega))];rfl
  have a' : (joint a k P i).h=false := by
    apply offB.mpr;rw [Nat.add_assoc,after _ (by omega) (by omega)];omega
  have h (j) (l : 1≤j) (u : j<i) : joint a k P j ∈ restricted true :=
    qOn (g _ l (by omega)) (onB.mpr (by rw [Nat.add_assoc];exact hh _ l u))
  have d : rem a k P i%2=0 := by
    unfold hs at low
    rw [grow _ (by omega),bit1 (show CrestPass.hole a P a by
        rw [CrestPass.hole,show 3*a+a=4*a by omega];exact fun p=>Nat.lt_irrefl _ (cap _ p)),
      Rim.popAdd _ (j:=k+i+1) (by omega) (by omega),
      pop0 (l:=k+i+1) (by intro y l u p;exact p ((after _ (by omega) u).mpr (by omega))),
      Rim.popAdd _ (j:=k+1) (by omega) (by omega),
      Rim.popAdd _ (j:=i+1) (by omega) (by omega),
      pop0 (l:=i+1) (by intro y l u p;exact p ((after _ (by omega) (by omega)).mpr (by omega))),
      Rim.popAdd _ (j:=2) (by omega) (by omega),grow _ (by omega : 1≤1),
      pop0 (by intro y l u;omega)] at low
    unfold rem Trio.left CrestPass.remains;rw [joint];simp only [spaceInk];omega
  rw [offB.mpr (show ¬P (4*a) from fun p=>Nat.lt_irrefl _ (cap _ p)),header,
    full _ (by omega) (by omega),full _ (by omega) (by omega)]
  by_cases r : i=3+2*n+1
  · subst i
    rw [show openAt solid solid (joint a k P (3+2*n+1)) 7 =
         stride solid (joint a k P (3+2*n+1)) 200 by
      have := g (3+2*n+1) (by omega) (by omega)
      simp [glyphs] at this
      rcases this with d|d|d|d <;> rw [d] <;> decide +kernel]
    refine read n (fun j l u=>h _ l (by omega)) (enter (g _ (by omega) (by omega)) a' ?_)
    unfold rem at d ⊢;rw [Trio.next _ _ _ (by omega)] at d;omega
  rw [full _ (by omega) (by omega),show openAt solid solid solid 7=200 by decide +kernel]
  exact light n l (by omega) e (g _ (by omega) t) a' (fun j l u=>full _ l (by omega)) h d

#print axioms lone
end Dawn

end
end Screen.DuoPass.FifthHigh
