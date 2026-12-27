import DuoPassSeed
namespace Screen.DuoPass
open Interval Layers
noncomputable section
variable {a c r m i b j x y : Nat} {P Q W : Board}

variable {l u t : Nat}

def augment (P W : Board) : Board := fun y => P y ∨ W y
def inside (l u : Nat) (W : Board) := ∀ y, W y → l≤y ∧ y<u

theorem carryOne (lo : ∀ x, P x → x<l) (width : u≤l+a)
    (w : inside l u W) (e : W x) (c : Nat) :
    cut a c (augment P W) x=augment P (fun z => W z ∧ z≠x) := by
  have := w _ e
  funext z; apply propext
  unfold cut augment D
  constructor
  · rintro ⟨p,d⟩
    exact p.imp id (fun h => ⟨h,by omega⟩)
  rintro (p|⟨k,d⟩)
  · exact ⟨.inl p,by have := lo _ p; omega⟩
  exact ⟨.inr k,by have := w _ k; omega⟩

theorem carry (lo : ∀ x, P x → x<l) (width : u≤l+a)
    (w : inside l u W) (e : pop W l u%2=t)
    (respond : ∀ V, inside l u V → pop V l u%2=t → ∀ x, P x →
      ¬Loss a c off (cut a c (augment P V) x))
    (odd : t=1 → ¬Loss a c off P) :
    Loss a c off (augment P W) := by
  induction h : pop W l u using Nat.strongRecOn generalizing W with
  | ind n ih =>
    apply recursion.mpr
    refine ⟨fun v => v,?_⟩
    rintro ⟨x,z,g⟩
    rcases z with p|p
    · exact respond _ w e _ p g
    rw [carryOne lo width w p] at g
    let U : Board := fun y => W y ∧ y≠x
    have wu : inside l u U := fun y d => w y d.1
    have d : pop U l u + 1=pop W l u :=
      popDrop (w _ p).1 (w _ p).2 p (fun _ _ _ => Iff.rfl)
    by_cases r : pop U l u=0
    · have b : augment P U=P := by
        funext y; apply propext
        apply or_iff_left
        intro k
        have f := monoPop (l:=l) U (show y+1≤u by have := (wu _ k).2; omega)
        rw [pop,ite_eq_left (wu _ k).1,bit1 k] at f; omega
      change Loss a c off (augment P U) at g
      rw [b] at g
      exact odd (by omega) g
    obtain ⟨y,j,b,k⟩ := popPoint r
    let V : Board := fun z => U z ∧ z≠y
    have wv : inside l u V := fun z f => wu z f.1
    have f : pop V l u+1=pop U l u := popDrop j b k (fun _ _ _ => Iff.rfl)
    refine (recursion.mp g).2 ⟨y,.inr k,?_⟩
    rw [carryOne lo width wu k]
    exact ih (pop V l u) (by omega) wv (show pop V l u%2=t by omega) rfl

theorem cover (w : inside l u W) (e : ∀ z, l≤z → z<u → D a c x z ∨ D a c y z) :
    duo a c (augment P W) x y=duo a c P x y := by
  funext z; apply propext
  refine ⟨?_,fun k => ⟨⟨.inl k.1.1,k.1.2⟩,k.2⟩⟩
  rintro ⟨⟨v,d⟩,k⟩
  rcases v with p|p
  · exact ⟨⟨p,d⟩,k⟩
  exact False.elim ((e z (w z p).1 (w z p).2).elim d k)

theorem clearing (w : inside l u W) (e : ∀ z, l≤z → z<u → D a c x z ∨ D a c y z)
    (p : cut a c P x y) (g : Loss a c off (duo a c P x y)) :
    ¬Loss a c off (cut a c (augment P W) x) := by
  intro v
  exact (recursion.mp v).2 ⟨y,⟨.inl p.1,p.2⟩,by change Loss a c off (duo a c (augment P W) x y); rwa [cover w e]⟩

#print axioms carry
#print axioms clearing

end
end Screen.DuoPass

