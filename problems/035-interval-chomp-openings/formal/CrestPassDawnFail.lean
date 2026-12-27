import CrestPassDawnVoid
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


open Current.Wide.Arch
variable {n : Nat}
theorem readFail (sz : Size a c k n) (ev : n%2=0) (w : n+3≤k)
    (f : Room a c (3*a) P) (q0 : P (3*a)) (cap : ∀ y, P y → y≤4*a)
    (few : pop (hole a P) (n+1) (k+1) ≤ 2)
    (go : ∀ m s, 3+2*m+3=n → (s,pop (hole a P) (n+1) (k+1)) ∈ rim →
      (∀ j, 1≤j → j≤n → joint a k P j ∈ glyphs) →
      CrestRead.inside (joint a k P) ⟨true,true,ink P (4*a)⟩ m (header m (joint a k P) s)=0) :
    ¬Loss a c off P := by
  have :=sz.sum; have :=sz.offset; have :=sz.big; have :=sz.odd
  obtain ⟨r,eq⟩ : ∃ r, n+(1+2*r)=k := ⟨(k-n)/2,by omega⟩
  obtain ⟨m,e⟩ : ∃ m, 3+2*m+3=n := ⟨(n-6)/2,by omega⟩
  have g : ∀ j, 1≤j → j≤n → joint a k P j ∈ glyphs := by
    intro j l u
    unfold joint
    rw [onB.mpr (f.haveAt (2*a+j) (by omega) (by omega)),
      onB.mpr (f.haveAt (2*a+k+j) (by omega) (by omega))]
    cases ink P (3*a+j) <;> cases ink P (3*a+k+j) <;> decide
  have z : (outside n (Profile.slot a P) r 3,pop (hole a P) (n+1) (k+1)) ∈ rim := by
    rw [←eq] at few
    rw [←eq,←Nat.zero_add (pop _ _ _)]
    refine runOut r (.head _) (by omega) ?_ (by omega)
    intro j l u
    unfold Profile.slot
    rw [onB.mpr (f.haveAt (2*a+j) (by omega) (by omega))]
    cases ink P (3*a+j) <;> decide
  intro q
  have y:=(lowerBoard sz (CrestWord.certify eq e) f.toReady cap).mpr q
  rw [calculate,Profile.tip,onB.mpr (f.haveAt (2*a) (by omega) (by omega)),onB.mpr q0,go m _ e z g] at y
  contradiction

theorem lineWalk (n : Nat) (l : 2≤i) (u : i<x) (e : i%2=0) (t : x≤3+2*n)
    (b : x%2=1)
    (z : (joint a k P i).q=true)
    (w : ∀ j, 1≤j → j<i → (joint a k P j).q=false)
    (f : ∀ j, 1≤j → j<x → joint a k P j ∈ restricted true)
    (r : joint a k P x ∈ picks true)
    (g : ∀ j, x<j → j≤3+2*n → joint a k P j=solid)
    (d : rem a k P x%2=0) :
    CrestRead.inside (joint a k P) right n 200 = 0 := by
  induction n with
  | zero =>
    have ux : x=3 := by omega
    subst x
    exact lineRead (d:=true) 0 l u e z w f r (by change (200,rem a k P 3%2) ∈ states true;rw [d];decide)
  | succ n ih =>
    by_cases q : x=3+2*(n+1)
    · subst x
      exact lineRead (d:=true) _ l u e z w f r (by rw [d];decide)
    rw [CrestRead.inside,g _ (by omega) (by omega),g _ (by omega) (by omega),
      show stride solid solid 200=200 by decide +kernel]
    exact ih (by omega) (fun j l u=>g _ l (by omega))

#print axioms readFail
#print axioms lineWalk
end Dawn

end
end Screen.DuoPass.FifthHigh
