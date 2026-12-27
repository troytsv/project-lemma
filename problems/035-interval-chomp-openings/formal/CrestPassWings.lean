import CrestPassForkFinal
import CrestPassFifthTests
import ZeroPass
namespace Screen.DuoPass.FifthHigh
open Interval Layers Current.Wide.Arch
noncomputable section
variable {a c r m i b j x y k u v : Nat} {P : Board}
set_option maxHeartbeats 1500000
open Current.Wide.Arch.CrestPass
open Screen.Coast


open Dawn

structure Leaves (a c k m : Nat) : Prop where
  offOdd : ∀ {P i}, Desk a c 1 P → 5≤i → i<m → i%2=1 → P (4*a+k+3) →
    pop P (4*a+k+3) (4*a+k+i)%2=0 → ¬goodAt a c off P (3*a+(k+i))
  offEven : ∀ {P i}, Desk a c 1 P → 4≤i → i<m → i%2=0 → ¬P (4*a+k+3) →
    pop P (4*a+k+3) (4*a+k+i)%2=0 → pop P (4*a+3) (4*a+k+3)%2=0 →
    ¬goodAt a c off P (3*a+(k+i))
  odd : ∀ {P i}, Band a c k (k+i) 3 P → 1≤i → i≤m → (i%2=1 ∨ i=2) →
    ys a k P%2=0 → Loss a c off P
  even : ∀ {P i}, Band a c k (k+i) 3 P → 4≤i → i≤m → i%2=0 →
    ys a k P%2=1 → Loss a c off P

theorem cutH (s : Bounds a c k m) (l : 1≤i) (u : i≤m) (P : Board) :
    ys a k (duo a c P (3*a+(k+i)) (3*a+3))=pop P (4*a+k+3+1) (4*a+k+i) := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l
  unfold ys
  by_cases b : i≤3
  · rw [pop0 (by intro y l u p;have :=p.1.2;have v:=p.2;unfold D at this v;omega),
      pop0 (by intros;omega)]
  rw [Rim.popAdd _ (j:=4*a+k+3+1) (by omega) (by omega),
    Rim.popAdd _ (l:=4*a+k+3+1) (j:=4*a+k+i) (by omega) (by omega),
    pop0 (by intro t l u p;exact p.2 (by unfold D;omega)),
    pop0 (l:=4*a+k+i) (by intro t l u p;exact p.1.2 (by unfold D;omega)),
    Nat.zero_add,Nat.add_zero]
  apply popEq;intro t l u;rw [duo_eq];apply and_iff_left;unfold Gone D;omega

theorem oneH (s : Bounds a c k m) (r : Leaves a c k m) (h : Desk a c 1 P)
    (f : Flag a k P) (l : 1≤i) (u : i≤m) : ¬goodAt a c off P (3*a+(k+i)) := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l;have :=s.e
  by_cases e : headCount a k i P%2=1
  · exact (oddH s (evenTop s) h l u e).reject
  have z:=lane s h (by omega : 2≤3) (by omega) (by omega : 3<k+i) (by omega)
  have a₀ (p : Loss a c off (duo a c P (3*a+(k+i)) (3*a+3))) :
      ¬goodAt a c off P (3*a+(k+i)) :=
    (h.f.pairOn (by omega) (by omega) (by omega) (by omega) (by unfold D;omega) p).reject
  by_cases j : i≤3
  · apply a₀
    exact r.odd z l u (by omega) (by rw [cutH s l u,pop0 (by intros;omega)])
  unfold headCount at e
  have v : pop P (4*a+k+3) (4*a+k+i)%2=0 := by omega
  rw [Rim.popAdd _ (j:=4*a+k+3+1) (by omega) (by omega),
    grow _ (by omega),pop0 (by intros;omega)] at e
  by_cases y : P (4*a+k+3)
  · by_cases t : i%2=1
    · exact r.offOdd h (by omega) (by omega) t y v
    rw [bit1 y] at e
    exact a₀ (r.even z (by omega) u (by omega) (by rw [cutH s l u];omega))
  by_cases b : i=m
  · subst i;exact Fork.finalH s h f y v
  by_cases t : i%2=0
  · exact r.offEven h (by omega) (by omega) t y v (Fork.parityX s h y f)
  rw [bit0 y] at e
  exact a₀ (r.odd z l u (by omega) (by rw [cutH s l u];omega))

theorem one (s : Bounds a c k m) (r : Leaves a c k m) : One a c k := by
  intro P h f x l u
  have :=s.sum;have :=s.offset
  obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 3*a≤x)
  by_cases t : i≤k
  · exact Dawn.left s (evenTop s) (closeBoth s).1 (closeBoth s).2 h f (by omega) t
  rw [show i=k+(i-k) by omega]
  exact oneH s r h f (by omega) (by omega)

theorem highTests (s : Params a c r m) (h : 10≤m) (w : 3*m≤r)
    (t : Leaves a c (r-1) m) : Tests a c r m := by
  have :=s.length;have :=s.cm;have :=s.em;have :=s.even
  have sz : Size a c (r-1) m:=⟨by omega,by omega,by omega,by omega,by omega⟩
  exact tests s h w (zero sz s.em h (by omega)) (one ⟨sz,s.em,h,by omega⟩ t)

#print axioms highTests

end
end Screen.DuoPass.FifthHigh
