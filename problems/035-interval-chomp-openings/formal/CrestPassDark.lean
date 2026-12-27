import CrestPassShelf
namespace Screen.DuoPass.FifthHigh
open Interval Layers Current.Wide.Arch
noncomputable section
variable {a c r m i b j x y k u v : Nat} {P : Board}
set_option maxHeartbeats 1500000
open Current.Wide.Arch.CrestPass
open Screen.Coast

def Night (a k m : Nat) (P : Board) := ¬P (3*a+(k+m))

def Last (a c k m : Nat) : Prop :=
  ∀ P, Shelf a c k m P → Night a k m P → ¬goodAt a c off P (3*a-1)

theorem Shelf.stop (s : Bounds a c k m) (h : Shelf a c k m P)
    (night : Night a k m P) (cap : ∀ x, P x → x<4*a) : Loss a c off P := by
  have :=s.sum;have :=s.offset
  exact Narrow.bare s h.f h.zero (fun _ p=>Nat.le_of_lt (cap _ p))
    (.inr (iff_of_false (fun p=>Nat.lt_irrefl _ (cap _ p)) (by rw [Nat.add_assoc];exact night))) h.low
    (by rw [pop0 (by intro i l u r;exact r (h.mid _ (by omega) (by omega)))] ;omega)

theorem Shelf.qa (s : Bounds a c k m) (h : Shelf a c k m P)
    (night : Night a k m P) (l : 3≤i) (u : i<a) : ¬goodAt a c off P (3*a+i) := by
  have :=s.offset;have :=s.l;have :=s.w;have :=s.sum
  rintro ⟨p,g⟩
  obtain ⟨j,v,w,d⟩ : ∃ j, m<j ∧ j≤k ∧ j≠i :=
    ⟨if i=m+1 then m+2 else m+1,by split <;> omega⟩
  let R:=duo a c P (3*a+i) (3*a+j)
  have q (t) (b : t<a) : R (3*a+t) ↔ P (3*a+t) ∧ t≠i ∧ t≠j := by
    unfold R;rw [duo_eq];apply and_congr_right;intro _;unfold Gone D;omega
  have cap (y) (r : R y) : y<4*a := by
    apply Nat.lt_of_not_ge;intro e
    have :=h.cap y r.1.1 e;exact r.2 (by unfold D;omega)
  have z : hs a R%2=0 := by
    have oneStep (P : Board) (t) (l : 1≤t) (u : t<a) (p : P (3*a+t)) :
        hs a (cut a c P (3*a+t))=hs a P+1 := by
      have b :=popDrop (P:=CrestPass.hole a (cut a c P (3*a+t))) (Q:=CrestPass.hole a P) l
        (show t<a+1 by omega) (fun q=>q.2 (.inl rfl)) (by
          intro y l v;unfold CrestPass.hole cut
          by_cases e : y=t
          · subst y;simp [p,D]
          rw [and_iff_left (by unfold D;omega : ¬D a c (3*a+t) (3*a+y)),and_iff_left e])
      exact b.symm
    have :=h.low
    unfold R duo
    rw [oneStep _ _ (by omega) (by omega) ⟨h.mid _ v w,by unfold D;omega⟩,
      oneStep _ _ (by omega) (by omega) p]
    omega
  have g0 : R (3*a) := ⟨⟨h.zero,by unfold D;omega⟩,by unfold D;omega⟩
  have few : pop (CrestPass.hole a R) (m+1) (k+1)≤2 := by
    by_cases b : m<i ∧ i≤k
    · exact Nat.le_of_eq (Incline.double (i:=i) (x:=j) (by omega) (by omega)
        (by omega) (by omega) d.symm (by intro t l u;rw [CrestPass.hole,q t (by omega),
          iff_true_intro (h.mid _ (by omega) (by omega))];simp only [true_and];omega))
    rw [popSingle (x:=j) (by omega) (by omega) (fun p=>p.2 (.inl rfl))
      (by intro t l u p;rw [CrestPass.hole,q t (by omega),iff_true_intro
        (h.mid _ (by omega) (by omega))] at p;simp only [true_and] at p;omega)]
    omega
  exact (Interval.recursion.mp g).2 ⟨_,⟨h.mid j v w,by unfold D;omega⟩,
    Narrow.bare s (kept s.toSize h.f (by omega) (by omega)) g0
      (fun _ t=>Nat.le_of_lt (cap _ t))
      (.inr (iff_of_false (fun p=>Nat.lt_irrefl _ (cap _ p)) (fun p=>night (by rw [←Nat.add_assoc];exact p.1.1)))) z few⟩

theorem dark (s : Bounds a c k m) (g : Last a c k m)
    (h : Shelf a c k m P) (night : Night a k m P) : Loss a c off P :=
  h.loss (I:=Night a k m) s night (fun _ _ t j _ u=>t (j _ u))
    (fun _ r=>r.stop s) g (fun _ r t _=>r.qa s t)

#print axioms dark

end
end Screen.DuoPass.FifthHigh
