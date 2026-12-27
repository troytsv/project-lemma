module

public import Lemma034.SlatePack

@[expose] public section

namespace Chomp.Table
open Numbers Series Fan Exchange Box Spikes Actual Fence Garden Band Circuit
variable {S C D E W T X M G U V A B : Pool} {J d m N x y i j k p q r a b : Nat}
variable {L I R : List Nat} {f g w v h : Nat → Nat}
variable {P Y : Bool → Pool} {K : Chain.Arena} {Z : Chain.Net}
def agree (S C D : Pool) (x y : Nat) :=
  ∀ i, C i ∨ D i → (above S x i ↔ above S y i)

namespace Roster
variable (u : Roster E T C D J f g w) (l : Site S E W T J d m) (o : Ordinary E C D X M f h)
include u l o

theorem equality (p' : M p) : agree S (shift (top J m) C) (shift (top J m) D)
    (bot J m+p) (bot J m+h p) := by
  obtain ⟨t,_,_,r⟩ := o.pair p p'
  have a := (o.priv p p').1
  have b := (o.priv _ t).1
  rintro _ (⟨i,z,rfl⟩ | ⟨i,z,rfl⟩)
  · rw [l.row a (u.left i z),l.row b (u.left i z)]
    exact r i (.inl z)
  rw [l.row a (u.right i z),l.row b (u.right i z)]
  exact r i (.inr z)

theorem matched :
    ∃ F : Nat → Nat, ∀ p, packet S E M J m p → packet S E M J m (F p) ∧ p≠F p ∧ F (F p)=p ∧
      agree S (shift (top J m) C) (shift (top J m) D) p (F p) := by
  classical
  obtain ⟨H,t⟩ := l.mates (u.odd l.loc) u.total
  let F := fun x => if shift (bot J m) E x then rise (bot J m) h x else H x
  refine ⟨F,?_⟩
  rintro p (⟨x,e,rfl⟩ | e)
  · obtain ⟨y,a,b,_⟩ := o.pair x e
    have c : F (bot J m+x)=bot J m+h x := by simp [F,shift_test,(o.priv _ e).1,rise_step]
    rw [c]
    refine ⟨.inl ⟨_,y,rfl⟩,fun s => a (Nat.add_left_cancel s),?_,u.equality l o e⟩
    simp [F,shift_test,(o.priv _ y).1,rise_step,b]
  obtain ⟨y,a,b⟩ := t p e
  have r : F p=H p := ite_eq_right e.2
  rw [r]
  refine ⟨.inr y,a.symm,(ite_eq_right y.2).trans b,?_⟩
  intro j z
  have z0 : shift (top J m) T j := z.elim (shift_sub u.left j) (shift_sub u.right j)
  exact iff_of_false (l.spare e.1.1 (fun _ => id) e.2 _ z0)
    (l.spare y.1.1 (fun _ => id) y.2 _ z0)

end Roster
end Chomp.Table
