import GBase
namespace EvenG
open Interval Layers EvenH
noncomputable section
variable {a c r d x y b i j l k t v z n m s q u w p : Nat} {P Q : Board}

theorem guardUp (g : F a c r d m s) (h : a≤x) :
    bell d m (cut a c P x) ↔ bell d m P := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have eq (l u : Nat) (v : u≤a) : pop (cut a c P x) l u=pop P l u :=
    popEq (fun _ _ b=>before (by omega))
  unfold bell
  rw [eq _ _ (by omega),eq _ _ (by omega),before (by omega)]
  have e := forall_congr' (fun j=>imp_congr_right (fun _ : m-1≤j=>imp_congr_right
    (fun l : j<d-m=>not_congr (before (P:=P) (x:=x) (y:=j) (c:=c) (a:=a) (by omega)))))
  rw [e]

def sweep (a c d m : Nat) (P : Board) :=
  ∀ x, x<a → P x → ∃ y, y<a ∧ cut a c P x y ∧
    ¬bell d m (duo a c P x y) ∧ ∀ z, duo a c P x y z → z<a

structure Peeling (a c r d m : Nat) (P : Board) : Prop where
  row : GRow a c d P
  shut : ¬bell d m P
  even : bot a P%2=0
  short : ∀ z, P z → z<2*a+r
  all : sweep a c d m P

theorem sweep.after (g : F a c r d m s) (e : sweep a c d m P) (h : a≤i) :
    sweep a c d m (cut a c P i) := by
  intro x l p
  obtain ⟨y,u,q,k,t⟩ := e _ l p.1
  refine ⟨y,u,⟨(before (by omega)).mpr q.1,q.2⟩,?_,
    fun z b=>t z ⟨⟨b.1.1.1,b.1.2⟩,b.2⟩⟩
  have eq : duo a c (cut a c P i) x y=cut a c (duo a c P x y) i := by
    funext z; apply propext; unfold duo cut; simp only [and_assoc,and_left_comm,and_comm]
  rw [eq,guardUp g h]
  exact k

theorem noBase (g : F a c r d m s) (s : Peeling a c r d m P) (p : win a c d m P x) :
    a≤x := by
  apply Nat.le_of_not_gt; intro u
  obtain ⟨y,l,h,k,v⟩ := s.all _ u p.1
  have := bd u p.1 c; have := bd l h c; have := s.even
  exact (recursion.mp p.2).2 ⟨y,h,(bareG g v).mpr ⟨k,by unfold duo; omega⟩⟩

end
end EvenG
