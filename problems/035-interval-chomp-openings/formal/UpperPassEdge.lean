import UpperPassShield
namespace UpperPass
open Interval Rim Rim.Fans
noncomputable section
variable {a c k m x y z i j l r e t u v : Nat} {P Q : Board}

structure Edge (a c k m : Nat) (P : Board) : Prop extends Base a c k m P where
  pre : ∀ i, i<k → P (a+i)
  wide : ∀ i, i<k-1 → P (2*a+i)

def alarm (a k : Nat) (P : Board) :=
  (P (a+k) ∧ pop P (2*a+k-1) (2*a+k+1)%2=1) ∨
  (pop P (a+k) (a+k+2)%2=1 ∧ pop P (2*a+k-1) (2*a+k+2)%2=0)

theorem Edge.earlyC (s : Edge a c k m P) (f : Pass a c) (v : j<k-1) :
    Win a c (cut a c P (2*a+j)) := by
  have := s.s.arith
  exact replyC f s.toBase (e:=k-1) (by omega) (by omega) (fun i u => s.pre i (by omega)) s.wide v (.inl (by omega))

theorem Edge.blocks (s : Edge a c k m P) :
    (Fans.low a (k+1) P%2=1 ↔ P (a+k)) ∧
    (Fans.low a (k+2) P%2=1 ↔ pop P (a+k) (a+k+2)%2=1) := by
  have := s.s.arith
  have e : pop P a (a+k) = k := lowFull s.pre
  unfold Fans.low
  rw [←Nat.add_assoc,←Nat.add_assoc,popAdd P (l:=a) (j:=a+k) (r:=a+k+2) (by omega) (by omega),
      pop,ite_eq_left (by omega : a≤a+k),e]
  rcases digit P (a+k) with ⟨_,h⟩|⟨_,h⟩
  · exact ⟨iff_of_true (by omega) h,by omega⟩
  exact ⟨iff_of_false (by omega) h,by omega⟩

theorem Edge.window (s : Edge a c k m P) (l : k≤i) (r : i≤k+2) :
    pop P (2*a+i-m) (2*a+i) = k-1+m-i + pop P (2*a+k-1) (2*a+i) := by
  have := s.s.arith
  rw [popAdd _ (j:=2*a+k-1) (by omega) (by omega),popfull (by
    intro t u v
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 2*a≤t by omega)
    exact s.wide j (by omega))]
  omega

theorem Edge.test (s : Edge a c k m P) : Calm a c m P ↔ ¬alarm a k P := by
  have := s.s.arith
  obtain ⟨u,d⟩ := s.blocks
  have x := s.window (i:=k+1) (by omega) (by omega)
  have y := s.window (i:=k+2) (by omega) (by omega)
  rw [←Nat.add_assoc] at x y
  unfold alarm
  rw [←u,←d]
  constructor
  · rintro h (⟨b,n⟩|⟨b,n⟩)
    · have := h (k+1) (by omega) (by omega) b; rw [←Nat.add_assoc] at this; omega
    have := h (k+2) (by omega) (by omega) b; rw [←Nat.add_assoc] at this; omega
  intro t i l r b
  by_cases v : i≤k-1
  · rw [allWindow s.s s.wide (by omega) v]; omega
  rcases (show i=k ∨ i=k+1 ∨ i=k+2 by omega) with rfl|rfl|rfl
  · rw [lowFull s.pre] at b; omega
  · have q : pop P (2*a+k-1) (2*a+k+1)%2≠1 := fun j => t (.inl ⟨b,j⟩)
    rw [←Nat.add_assoc]; omega
  have q : pop P (2*a+k-1) (2*a+k+2)%2≠0 := fun j => t (.inr ⟨b,j⟩)
  rw [←Nat.add_assoc]; omega

theorem Edge.fire (s : Edge a c k m P) (f : Pass a c) (q : alarm a k P) :
    Win a c P := by
  have := s.s.arith
  have l : ∃ i, m<i ∧ i<a-c ∧ Fans.low a i P%2=1 ∧ pop P (2*a+i-m) (2*a+i)%2=0 := by
    apply Classical.byContradiction; intro h
    apply s.test.mp _ q
    intro i lo hi t
    have : pop P (2*a+i-m) (2*a+i)%2≠0 := fun x => h ⟨i,lo,hi,t,x⟩
    omega
  obtain ⟨i,lo,hi,b,d⟩ := l
  apply Play.pick (s.allA i hi)
  have ll : Fans.low a i (cut a c P i) = Fans.low a i P := by
    apply popEq; intro t u v; exact and_iff_left (by unfold D; omega)
  have e : Fans.top a i (cut a c P i)=pop P (2*a+i-m) (2*a+i) := by
    unfold Fans.top
    rw [popAdd _ (j:=2*a+i-m) (by omega) (by omega),pop0 (by
      intro t u v h; apply h.2; unfold D; omega),Nat.zero_add]
    apply popEq; intro t u v; exact and_iff_left (by unfold D; omega)
  refine f.one (s.legal.cutAt (by omega)) ⟨s.tail,by unfold D; omega⟩ hi ?_
    ⟨s.allB 0 (by omega),by unfold D; omega⟩ (fun t => t.2 (by unfold D; omega))
    (misses s.s ?_ hi) (by rwa [ll]) (by rwa [e])
  · intro t p; have z := p.2; unfold D at z; omega
  intro t u; rw [cut,and_iff_right (s.allA _ u)]; unfold D; omega

end
end UpperPass
