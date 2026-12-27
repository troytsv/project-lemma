import ArchSpanRepair
namespace Current.Wide.Arch
open Interval Watch
noncomputable section
variable {a c k n i j r h g m u t x y b : Nat} {P Q : Pos}
namespace Span
open Current.Wide.Arch.Gate
set_option maxHeartbeats 1550000
variable {d L e z p : Nat}

def Again (a c : Nat) (F : Pos→Prop) (P : Pos) :=
  ∀ x y, P x → F (duo a c P x y) → Loss a c off (duo a c P x y)

theorem defend {F : Pos→Prop}
    (edge : ∀ Q, F Q → ∀ x, Q x → x<b)
    (respond : ∀ Q, F Q → Again a c F Q → ∀ x, Q x → ¬goodAt a c off Q x)
    (f : F P) : Loss a c off P := by
  induction z : count P b using Nat.strongRecOn generalizing P with
  | ind d ih =>
    have ret : Again a c F P := by
      intro x y p q
      have dec : count (duo a c P x y) b<count P b :=
        size_down (fun _ u=>u.1.1) p (fun t=>t.1.2 (.inl rfl)) _ (edge _ f _ p)
      exact ih _ (z ▸ dec) q rfl
    exact Interval.recursion.mpr ⟨id,fun ⟨x,p⟩=>respond P f ret x p.1 p⟩

theorem spoil (s : Data a c k n) (h : Floor a c k P) (l : lo a k≤x)
    (q : key a k (cut a c P x)) : ¬goodAt a c off P x :=
  fun t=>(Interval.recursion.mp t.2).2 ⟨_,noise s (floorStep s h l) q⟩

theorem retaliate (p : cut a c P x y) (q : Loss a c off (duo a c P x y)) :
    ¬goodAt a c off P x := fun t=>(Interval.recursion.mp t.2).2 ⟨_,p,q⟩

theorem shared2 (s : Data a c k n) (h : Floor a c k P)
    (l : lo a k≤x) (u : lo a k≤y) : Floor a c k (duo a c P x y) :=
  floorStep s (floorStep s h l) u

theorem drop2 (l : i≤x) (r : x<j) (v : i≤y) (d : y<j) (b : j≤i+a) (p : P x)
    (q : cut a c P x y) : pop (duo a c P x y) i j+2=pop P i j := by
  have h:pop (cut a c P x) i j+1=pop P i j:=
    popDrop l r p fun _ a b=>and_congr_right fun _=>by unfold D;omega
  have u:pop (duo a c P x y) i j+1=pop (cut a c P x) i j:=
    popDrop v d q fun _ a b=>and_congr_right fun _=>by unfold D;omega
  omega

def two (P : Pos) (i j r : Nat) := pop P i j%2=0 ∧ pop P j r%2=0

theorem paired (l : i≤x) (u : x<r) (p : P x) (b : r≤i+a) (t : two P i j r)
    (e : i≤j) (d : j≤r) (c : Nat) :
    ∃ y, i≤y ∧ y<r ∧ cut a c P x y ∧ two (duo a c P x y) i j r := by
  unfold two at *
  by_cases v:x<j
  · obtain ⟨y,g,h,f,k⟩:=popOther l v p t.1
    have q:cut a c P x y:=⟨f,by unfold D;omega⟩
    have h₁:=drop2 l v g h (by omega) p q
    have h₂:pop (duo a c P x y) j r=pop P j r:=
      popEq fun z l u=>by rw [duo_eq,and_iff_left (by unfold Gone D;omega)]
    exact ⟨_,g,by omega,q,by omega⟩
  obtain ⟨y,g,h,f,k⟩:=popOther (by omega : j≤x) u p t.2
  have q:cut a c P x y:=⟨f,by unfold D;omega⟩
  have h₁:=drop2 (by omega) u g h (by omega) p q
  have h₂:pop (duo a c P x y) i j=pop P i j:=
    popEq fun z l u=>by rw [duo_eq,and_iff_left (by unfold Gone D;omega)]
  exact ⟨_,by omega,h,q,by omega⟩

theorem below2 (p : i<x) (q : i<y) : duo a c P x y i ↔ P i := by
  rw [duo_eq,and_iff_left (by unfold Gone D;omega)]

theorem keep2 (p : j≤x) (q : j≤y) : pop (duo a c P x y) i j = pop P i j :=
  popEq fun _ _ u=>below2 (by omega) (by omega)
#print axioms defend
#print axioms paired
end Span
end
end Current.Wide.Arch

