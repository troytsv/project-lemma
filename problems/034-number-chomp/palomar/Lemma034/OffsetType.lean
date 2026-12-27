module

public import Lemma034.OffsetHoles

@[expose] public section

namespace Chomp.Band
open Numbers Series Fan Exchange Box Spikes Actual Fence
variable {S U V R A B C D E W X M Z : Pool} {m d h N x y i j k a b p q r t z : Nat}
variable {P Y : Bool → Pool} {l : List Nat} {f v : Nat → Nat} {K : Chain.Arena}

namespace Base
variable (w : Base S R m d h)
include w

theorem sorted : num m R = num m (quiet R m) + num d (engaged R) + 1 := by
  have := w.two
  have e := splitNum m R (engaged R)
  have hi : num m (fun i => R i ∧ engaged R i)=num d (engaged R) := by
    rw [counted (V:=engaged R) (fun _ _ => ⟨And.right,fun t => ⟨t.1,t⟩⟩)]
    apply Box.pad (by have := w.pad; omega)
    intro i l _
    exact Box.miss (fun t => by have := (w.busy t).2.2; have := w.lt; omega)
  have lo : num m (fun i => R i ∧ ¬engaged R i)=num m (quiet R m)+1 := by
    apply take_one (x:=0) (by omega) ⟨w.zero,fun g => Nat.lt_irrefl _ (w.busy g).2.1⟩
    exact fun _ b => ⟨fun p => ⟨⟨p.2.1,p.2.2.2⟩,p.2.2.1⟩,fun p => ⟨b,p.1.1,p.2,p.1.2⟩⟩
  omega

theorem typeCount : num (m+d) (PF S) + num d (engaged R)+1=m := by
  have all := splitAll m R
  have lo : num (m+d) (quiet R m) = num m (quiet R m) := by
    apply Box.pad (by omega)
    exact fun _ b _ => Box.miss (fun t => Nat.not_lt_of_ge b t.1)
  have hi : num (m+d) (shift m (fun a => ¬R a))=num m (fun a => ¬R a) := by
    have e : num m (fun a => ¬R a)=num d (fun a => ¬R a) := by
      apply Box.pad (by have := w.pad; omega)
      exact fun _ b _ => Box.miss (fun p => p (w.full _ b))
    rw [e]
    exact shift_count (Nat.le_refl (m+d)) (fun _ _ => Iff.rfl)
      (fun _ p => Nat.lt_of_not_ge (fun b => p (w.full _ b)))
  have both := Garden.add2 (fun i v => by
    rintro ⟨j,_,rfl⟩
    have := v.1
    omega) (fun i => w.pf (i:=i)) (m+d)
  have := w.sorted
  omega
end Base
end Chomp.Band
