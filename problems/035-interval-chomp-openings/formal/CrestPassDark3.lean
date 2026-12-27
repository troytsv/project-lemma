import CrestPassDawnEven
import CrestPassRail3
namespace Screen.DuoPass.FifthHigh
open Interval Layers Current.Wide.Arch
noncomputable section
variable {a c r m i b j x y k u v : Nat} {P : Board}
set_option maxHeartbeats 1500000
open Current.Wide.Arch.CrestPass
open Screen.Coast


theorem Shelf3.flat3 (s : Bounds a c k m) (h : Shelf3 a c k m P) :
    Shelf3 a c k m (FifthHigh.flat a P) := by
  have :=s.offset;have :=s.sum;have :=s.l
  have r : Room a c (3*a) (FifthHigh.flat a P) := by
    refine ⟨⟨⟨fun _ p=>h.f.ok.1 _ p.1,?_⟩,fun x l u=>⟨h.f.gen x l u,by omega⟩⟩,
      fun x l u=>⟨h.f.haveAt x l u,by omega⟩⟩
    intro y p x g i d
    have :=p.2
    exact ⟨h.f.ok.2 _ p.1 _ g i d,by omega⟩
  refine ⟨r,⟨h.zero,by omega⟩,fun p=>h.first p.1,fun p=>h.second p.1,
    fun i l u=>⟨h.mid i l u,by omega⟩,fun x p l=>by have :=p.2;omega,?_,?_⟩
  · unfold hs
    rw [popEq (Q:=CrestPass.hole a P) (by
      intro t l v;unfold CrestPass.hole FifthHigh.flat;apply not_congr
      exact and_iff_left_of_imp fun q=>by have :=h.cap _ q;omega)]
    exact h.low
  unfold ys
  rw [pop0 (by intro x l u p;have :=p.2;omega)]

theorem Shelf3.pair (s : Bounds a c k m) (h : Shelf3 a c k m P)
    (l : 4*a+k<x) (p : P x) (r : 4*a+k<y) (q : P y) (d : x≠y) :
    Shelf3 a c k m (duo a c P x y) := by
  have :=s.offset;have :=s.sum;have :=s.l
  have :=h.cap _ p (by omega);have :=h.cap _ q (by omega)
  refine ⟨kept s.toSize h.f (by omega) (by omega),
    ⟨⟨h.zero,by unfold D;omega⟩,by unfold D;omega⟩,fun p=>h.first p.1.1,fun p=>h.second p.1.1,
    fun i l u=>⟨⟨h.mid i l u,by unfold D;omega⟩,by unfold D;omega⟩,fun x p=>h.cap _ p.1.1,?_,?_⟩
  · rw [duo,extra (by omega),extra (by omega)];exact h.low
  have u:=h.high;unfold ys at u ⊢
  have :=dropTwo (a:=a) (c:=c) (l:=4*a+k+1) (b:=5*a) p q d (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  omega


theorem Shelf3.stop (s : Bounds a c k m) (h : Shelf3 a c k m P)
    (night : Night a k m P) (cap : ∀ x, P x → x<4*a) : Loss a c off P := by
  have :=s.sum;have :=s.offset
  exact Narrow.bare s h.f h.zero (fun _ p=>Nat.le_of_lt (cap _ p))
    (.inr (iff_of_false (fun p=>Nat.lt_irrefl _ (cap _ p)) (by rw [Nat.add_assoc];exact night))) h.low
    (by rw [pop0 (by intro i l u r;exact r (h.mid _ (by omega) (by omega)))] ;omega)

theorem Shelf3.qa (s : Bounds a c k m) (h : Shelf3 a c k m P)
    (night : Night a k m P) (l : 2≤i) (u : i<a) : ¬goodAt a c off P (3*a+i) := by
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
    have :=h.low
    unfold R duo
    rw [Dawn.dual s (P:=cut a c P (3*a+i)) (i:=j) ⟨h.mid _ v w,by unfold D;omega⟩ (by omega) (by omega),
      Dawn.dual s p (by omega) (by omega)]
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


theorem dark3 (s : Bounds a c k m) (t : Last3 a c k m)
    (h : Shelf3 a c k m P) (g : Night a k m P) : Loss a c off P := by
  have :=s.offset;have :=s.sum;have :=s.l;have :=s.w
  induction n : count P (5*a) using Nat.strongRecOn generalizing P with
  | ind v ih =>
    refine Interval.recursion.mpr ⟨id,?_⟩
    rintro ⟨x,p,d⟩
    by_cases b : 4*a≤x
    · obtain ⟨r,t⟩:=h.cap _ p b
      obtain ⟨y,l,u,q,w⟩:=popOther (by omega : 4*a+k+1≤x) t p h.high
      have dec:=size_down (Q:=duo a c P x y) (fun _ p=>p.1.1) p
        (fun p=>p.1.2 (.inl rfl)) (5*a) t
      exact (Interval.recursion.mp d).2 ⟨_,⟨q,by unfold D;omega⟩,
        ih _ (n ▸ dec) (h.pair s r p (by omega) q w.symm)
          (fun p=>g p.1.1) rfl⟩
    by_cases b : x=3*a
    · subst x
      refine (CoastPass.zero s.toSize s.e (b:=3*a+1) ⟨h.f.toReady,?_⟩ (by omega)).reject ⟨p,d⟩
      intro y l v;by_cases u : y<3*a
      · exact h.f.haveAt _ l u
      rw [show y=3*a by omega];exact h.zero
    by_cases b : 3*a<x
    · obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 3*a≤x)
      have r : i≠1:=by intro w;subst i;exact h.first p
      exact h.qa s g (i:=i) (by omega) (by omega) ⟨p,d⟩
    by_cases n : x=3*a-1
    · subst x;exact t _ h g ⟨p,d⟩
    by_cases v : 2*a+k+2≤x
    · obtain ⟨t,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 2*a≤x)
      rw [show t=k+(t-k) by omega] at p d
      exact (Narrow.Interior.low s h.f h.zero h.first (h.mid _ (by omega) (by omega))
        (by omega : 2≤t-k) (by omega)) ⟨p,d⟩
    have r := (h.flat3 s).stop s (fun p=>g p.1) (fun _ p=>p.2)
    refine (Interval.recursion.mp r).2 ⟨x,⟨p,by omega⟩,?_⟩
    have eq : cut a c (FifthHigh.flat a P) x = cut a c P x := by
      funext y;apply propext;constructor
      · exact fun p=>⟨p.1.1,p.2⟩
      refine fun q=>⟨⟨q.1,?_⟩,q.2⟩
      have :=h.cap _ q.1;have z:=q.2;unfold D at z;omega
    rwa [eq]


#print axioms dark3

end
end Screen.DuoPass.FifthHigh
