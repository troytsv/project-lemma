import CrestPassDawnArch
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


theorem oddReach (s : Bounds a c k m) (g : EvenY a c k m)
  (h : Odd a c k P) (z : Reach a k m P) :
  Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w

  have pair (x) (p : P x) (l : 4*a+k<x) : Answer a c P (3*a+1) x := by
    have f:=h.toRail.after s h.parQ h.parY h.absent l p
    have u : x<5*a:=by have :=h.top _ p (by omega);omega
    have j : x≠4*a+k+1 := by
      intro e;subst x;exact h.absent (h.toRail.link s p (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega))
    exact ⟨h.q1,⟨p,by unfold D;omega⟩,arch s f
      ⟨fun j l u=>⟨⟨z.1 _ l u,by unfold D;omega⟩,by unfold D;omega⟩,
        ⟨⟨z.2,by unfold D;omega⟩,by unfold D;omega⟩⟩⟩
  refine Interval.recursion.mpr ⟨id,?_⟩
  rintro ⟨x,p,d⟩
  by_cases l : x≤3*a
  · exact Narrow.allLow s h.f h.q0 h.q1 (h.toRail.mid s h.parY _ (by omega) (by omega))
      x l ⟨p,d⟩
  by_cases w : 4*a≤x
  · rcases h.top _ p w with rfl|⟨a',b⟩
    · exact h.tipExit s g ⟨p,d⟩
    exact ((pair _ p a').flip (by unfold D;omega)).reject ⟨p,d⟩
  obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 3*a≤x)
  by_cases a' : i=1
  · subst i
    have e:=h.parY;unfold ys at e
    obtain ⟨y,l,u,q⟩:=popPoint (P:=P) (l:=4*a+k+1) (r:=5*a) (by omega)
    exact (pair _ q (by omega)).reject ⟨p,d⟩
  exact dive s g (closeBoth s).1 h.toRail h.parQ (h.toRail.mid s h.parY)
    h.absent (by omega) (by omega) ⟨p,d⟩

def headCount (a k i : Nat) (P : Board) := pop P (4*a+k+3) (4*a+k+i)

theorem oddH (s : Bounds a c k m) (g : EvenY a c k m)
    (h : Desk a c 1 P) (l : 1≤i) (u : i≤m) (e : headCount a k i P%2=1) :
    Answer a c P (3*a+(k+i)) (3*a+2) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  let Q:=duo a c P (3*a+(k+i)) (3*a+2)
  have b:=lane s h (by omega : 2≤2) (by omega) (by omega : 2<k+i) (by omega)
  have v : 3<i := by
    by_cases z : i≤3
    · unfold headCount at e;rw [pop0 (by intros;omega)] at e;omega
    omega
  have y : ys a k Q=headCount a k i P := by
    unfold ys headCount
    rw [Rim.popAdd _ (j:=4*a+k+3) (by omega) (by omega),
      Rim.popAdd _ (l:=4*a+k+3) (j:=4*a+k+i) (by omega) (by omega),
      pop0 (by intro t l u p;exact p.2 (by unfold D;omega)),
      pop0 (l:=4*a+k+i) (by intro t l u p;exact p.1.2 (by unfold D;omega)),
      Nat.zero_add,Nat.add_zero]
    apply popEq;intro j l u;unfold Q;rw [duo_eq];apply and_iff_left;unfold Gone D;omega
  have t : Odd a c k Q:=⟨b.toRail,fun p=>p.2 (.inl rfl),b.hsOdd,by rwa [y]⟩
  refine h.f.pairOn (by omega) (by omega) (by omega) (by omega) (by unfold D;omega) ?_
  by_cases v : i=m
  · subst i;exact t.loss s g (closeBoth s).1 (fun p=>p.1.2 (.inl rfl))
  exact oddReach s g t ⟨fun j l u=>(b.low _ (by omega) (by omega)).mpr (by omega),
    (b.low _ (by omega) (by omega)).mpr (by omega)⟩

#print axioms oddH
end Dawn

end
end Screen.DuoPass.FifthHigh
