import UpperPassShort
namespace UpperPass
open Interval Rim Rim.Fans
noncomputable section
variable {a c k m x y z i j l r e t u v : Nat} {P Q : Board}

def High (a c : Nat) (P : Board) :=
  ∀ i, 1≤i → i<c-2 → H a c P i

def Ready (a c : Nat) (P : Board) :=
  (P (2*a-1) → High a c P) ∧
  ∀ i, i%2=1 → i<c-2 → Fans.far a c i P%2=1 → endsOdd a c i P

theorem High.ready (s : Frame a c k m) (h : High a c P) : Ready a c P := by
  have := s.arith
  refine ⟨fun _ => h,fun i o l _ => ⟨c-3,⟨by omega,by omega,h _ (by omega) (by omega),?_⟩,by omega⟩⟩
  omega

theorem shortA (f : Pass a c) (s : Base a c k m P) (u : 1≤i) (v : i≤m) (d : Ready a c P) :
    Win a c (cut a c P i) := by
  have := s.s.arith
  have h : Fans.low a i P=i := lowFull fun t l => s.allB t (by omega)
  have T := fun (p : (Fans.low a i P%2=0 ∧ Fans.far a c i P%2=0) ∨
      (Fans.low a i P%2=1 ∧ Fans.far a c i P%2=1 ∧ endsOdd a c i P)) =>
    Play.pick ⟨s.tail, by unfold D; omega⟩ (smallAT f s u (by omega) p)
  have all : i<m → P (2*a-1) → Fans.far a c i P%2=i%2 := by
    intro r w
    unfold Fans.far
    rw [popfull (by
      intro t x y
      have e := d.1 w (t-(2*a+1-c)) (by omega) (by omega)
      unfold H at e; rwa [Nat.add_sub_of_le (show 2*a+1-c≤t by omega)] at e)]
    omega
  have nil : m-1≤i → Fans.far a c i P=0 := farNil s.s
  by_cases odd : i%2=1
  · by_cases far : Fans.far a c i P%2=1
    · exact T (.inr ⟨by omega,far,d.2 i odd (by by_cases b : m-1≤i; have := nil b; omega; omega) far⟩)
    exact .pick ⟨s.allC 0 (by omega),by unfold D; omega⟩
      (zeroC f s u v odd (fun r w => by have := all r w; omega) (by omega))
  by_cases far : Fans.far a c i P%2=0
  · exact T (.inl ⟨by omega,far⟩)
  have r : i<m-1 := Nat.lt_of_not_ge fun h => far (by have := nil h; omega)
  have w : ¬P (2*a-1) := fun e => far (by have := all (by omega) e; omega)
  refine f.tip (i:=i) (s.legal.cutAt (by omega)) ⟨s.tail,by unfold D; omega⟩ (by omega) (by omega) (by omega) ?_ ?_ ?_ ?_ ?_
  · intro t l; rw [cut,and_iff_right (s.allA _ l)]; unfold D; omega
  · intro t q
    have ne : t≠2*a-1 := fun e => w (e ▸ q.1)
    have h := q.2; unfold D at h; omega
  · intro j l; exact ⟨s.allB j (by omega),by unfold D; omega⟩
  · intro j l; exact ⟨s.allC j (by omega),by unfold D; omega⟩
  unfold Fans.far at *
  rw [popEq (Q:=P) (by intro t x y; exact and_iff_left (by unfold D; omega))]
  omega

def Calm (a c m : Nat) (P : Board) :=
  ∀ i, m<i → i<a-c → Fans.low a i P%2=1 → pop P (2*a+i-m) (2*a+i)%2=1

theorem replyA (f : Pass a c) (s : Base a c k m P) (h : Ready a c P) (q : Calm a c m P)
    (v : i<a-c) : Win a c (cut a c P i) := by
  have := s.s.arith
  by_cases z : i=0
  · exact .exit ⟨⟨s.tail,by unfold D; omega⟩,.inl (fun g => g.2 (.inl z))⟩
  by_cases r : i≤m
  · exact shortA f s (by omega) r h
  by_cases ev : Fans.low a i P%2=0
  · exact .pick ⟨s.tail,by unfold D; omega⟩
      (smallAT f s (by omega) v (.inl ⟨ev,by rw [farNil s.s (by omega)]⟩))
  have k := q i (by omega) v (by omega)
  obtain ⟨t,l,r,p⟩ := popPoint (show pop P (2*a+i-m) (2*a+i)≠0 by omega)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 2*a≤t by omega)
  exact .pick ⟨p,by unfold D; omega⟩ (oneAC f s (by omega) v (by omega) k (by omega) (by omega) p)

theorem allWindow (s : Frame a c k m) (b : ∀ j, j<e → P (2*a+j)) (lo : m≤i) (u : i≤e) :
    pop P (2*a+i-m) (2*a+i) = m := by
  have := s.arith
  rw [popfull (by
    intro t h k
    have := b (t-2*a) (by omega)
    rwa [Nat.add_sub_of_le (show 2*a≤t by omega)] at this)]
  omega

theorem replyC (f : Pass a c) (s : Base a c k m P)
    (l : m+2≤e) (r : e≤k-1) (b : ∀ j, j<e → P (a+j)) (d : ∀ j, j<e → P (2*a+j))
    (v : j<e) (u : e%2=1 ∨ j+1<e) : Win a c (cut a c P (2*a+j)) := by
  have := s.s.arith
  by_cases tiny : j≤1
  · apply Play.pick (x:=m) ⟨s.allA _ (by omega),by unfold D; omega⟩
    change Lose a c (duo a c P (2*a+j) m)
    rw [swapped]
    rcases (show j=0 ∨ j=1 by omega) with rfl|rfl
    · exact zeroC f s (by omega) (by omega) (by omega) (by omega) (by rw [farNil s.s (by omega)])
    exact oneC f s
  let i := if j≤m+1 then m+2 else j+1+j%2
  have q : m<i ∧ i≤e ∧ j<i ∧ i≤j+m ∧ i%2=1 := by unfold i; split <;> omega
  apply Play.pick (x:=i) ⟨s.allA _ (by omega),by unfold D; omega⟩
  change Lose a c (duo a c P (2*a+j) i)
  rw [swapped]
  exact oneAC f s q.1 (by omega) (by rw [lowFull (fun t g => b _ (by omega))]; omega)
    (by rw [allWindow s.s d (by omega) (by omega)]; omega) (by omega) (by omega) (d j v)

end
end UpperPass
