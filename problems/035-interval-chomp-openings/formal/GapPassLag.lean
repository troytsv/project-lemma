import GapPassFar
import GapPassOdd
namespace Screen.Coast.GapPass
open Interval Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k n m r i j t x y z : Nat} {P R : Board}
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

open DuoPass DuoPass.Y

theorem stripes (s : Bounds a c k n) (b : Stripe a c k n P) : Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  induction r : count P (6*a) using Nat.strongRecOn generalizing P with
  | ind t ih =>
    have next {i} (l : 3≤i) (u : i<n) (o : i%2=1) (p : P (4*a+k+i)) :
        Answer a c P (4*a+k+i) (4*a+k+i+1) := by
      have dec := size_down (Q:=duo a c P (4*a+k+i) (4*a+k+i+1)) (fun _ p=>p.1.1) p
        (fun p=>p.1.2 (.inl rfl)) (6*a) (by omega)
      exact ⟨p,⟨(b.rowY i l u o).mp p,by unfold D;omega⟩,ih _ (r ▸ dec) (Stripe.next s b l u o) rfl⟩
    refine Interval.recursion.mpr ⟨id,?_⟩
    rintro ⟨y,p,d⟩
    by_cases l : y≤3*a
    · exact Narrow.allLow s b.f ((b.q 0 (by omega)).mpr (by omega)) ((b.q 1 (by omega)).mpr (by omega))
        ((b.q (k-1) (by omega)).mpr (by omega)) y l ⟨p,d⟩
    by_cases h : 4*a≤y
    · rcases b.cap y p with w|⟨w,v⟩|rfl
      · have : y=4*a ∨ y=4*a+1:=by omega
        rcases this with rfl|rfl
        · exact (Stripe.atZero s b).reject ⟨p,d⟩
        exact ((Stripe.atZero s b).flip (by unfold D;omega)).reject ⟨p,d⟩
      · obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 4*a+k≤y)
        by_cases o : i%2=1
        · exact (next (by omega) (by omega) o p).reject ⟨p,d⟩
        obtain ⟨j,rfl⟩ : ∃ j, i=j+1:=⟨i-1,by omega⟩
        rw [←Nat.add_assoc] at p d
        have q:=(b.rowY j (by omega) (by omega) (by omega)).mpr p
        exact ((next (by omega) (by omega) (by omega) q).flip (by unfold D;omega)).reject ⟨p,d⟩
      exact ((Stripe.side s b).flip (by unfold D;omega)).reject ⟨p,d⟩
    obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 3*a≤y)
    by_cases one : j=1
    · subst j;exact (Stripe.side s b).reject ⟨p,d⟩
    have two := (b.q j (by omega)).mp p
    by_cases hi : n<j
    · by_cases e : pop (cut a c P (3*a+j)) (4*a+k+3) (5*a)%2=0
      · exact (Stripe.exitEven s b hi (by omega) e).reject ⟨p,d⟩
      obtain ⟨i,u,v,o,rfl⟩:=Stripe.oddPlace s b hi (by omega) e
      exact (Stripe.exitOdd s b u v o e).reject ⟨p,d⟩
    by_cases t : j=n
    · subst j
      exact ((Stripe.center (i:=3) s b (by omega) (by omega)).flip (by unfold D;omega)).reject ⟨p,d⟩
    exact (Stripe.center (i:=j) s b (by omega) (by omega)).reject ⟨p,d⟩

theorem lagTwo (s : Bounds a c k n) (f : Room a c (3*a) P)
    (q : ∀ t, t<a → (P (3*a+t) ↔ t≠2))
    (top : ∀ t, P (4*a+t) ↔ t<2 ∨ k+2<t ∧ t<a ∨ a≤t ∧ t<a+2 ∧ t≠a+1) :
    Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  refine stripes s ⟨f,?_,(top 1).mpr (by omega),?_,?_,?_⟩
  · intro j r
    by_cases h : j<a
    · exact q _ h
    rw [show 3*a+j=4*a+0 by omega,top];omega
  · rw [show 5*a=4*a+a by omega,top];omega
  · intro z p
    by_cases l : z≤4*a+1
    · exact Or.inl l
    obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le (show 4*a≤z by omega)
    rw [top] at p;omega
  intro j l u _
  rw [Nat.add_assoc (4*a+k) j 1,Nat.add_assoc (4*a) k j,Nat.add_assoc (4*a) k (j+1),top,top]
  omega
#print axioms stripes
#print axioms lagTwo
end
end Screen.Coast.GapPass
