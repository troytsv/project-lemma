import NearLineMiddleAnchorPackets
import NearLineMiddleHallRows
namespace NearPass.Anchor
open Interval NearRim Band
noncomputable section
variable {a c x y i j l r z p h b t u v m e : Nat} {P Q : Board}
set_option maxHeartbeats 1000000

def Adjacent (P : Board) (l r x y : Nat) :=
  l≤x ∧ x<y ∧ y<r ∧ P x ∧ P y ∧
  pop P l x%2=0 ∧ (∀ t, x<t → t<y → ¬P t)

theorem arrange (p : P z) (b : l≤z) (u : z<r) (e : pop P l r%2=0) :
    ∃ x y, Adjacent P l r x y ∧ (z=x ∨ z=y) := by
  by_cases g : pop P l z%2=0
  · have h := Gap.add P (j:=z+1) (l:=l) (r:=r) (by omega) u
    rw [pop,ite_eq_left b,bit1 p] at h
    obtain ⟨y,v,t,q,d⟩ := popMin (show pop P (z+1) r≠0 by omega)
    exact ⟨_,_,⟨b,v,t,p,q,g,d⟩,.inl rfl⟩
  obtain ⟨x,v,t,q,d⟩ := Gap.popmax (show pop P l z≠0 by omega)
  refine ⟨_,_,⟨v,t,u,q,p,?_,d⟩,.inr rfl⟩
  rw [Gap.add P (j:=x+1) (by omega) t,pop,ite_eq_left v,bit1 q,pop0 (l:=x+1) d] at g
  omega

theorem Adjacent.left (g : Adjacent P l r x y) (_b : l≤t) (u : t≤r) (d : r≤l+a)
    (o : pop (duo a c P x y) l t%2=1) : pop P l t%2=1 := by
  obtain ⟨w,v,j,p,q,e,k⟩ := g
  by_cases h : t≤x
  · rw [popEq (Q:=P) (by intro z m n; exact duoSame (by omega) (by omega) (by omega) (by omega))] at o
    exact o
  by_cases i : y<t
  · have := duoCount p q (by omega) w (by omega) (by omega) i (show t≤l+a by omega) c
    omega
  have eq : pop (duo a c P x y) l t=pop P l x := by
    rw [Gap.add _ (j:=x) w (by omega),pop0 (l:=x) (by
      intro z n m f
      exact k z (by have := f.1.2; unfold D at this; omega) (by omega) f.1.1),Nat.add_zero]
    apply popEq
    intro z m n; exact duoSame (by omega) (by omega) (by omega) (by omega)
  omega

theorem Adjacent.right (g : Adjacent P l r x y) (b : l≤t) (u : t≤r) (d : r≤l+a)
    (e : pop P l r%2=0) (o : pop (duo a c P x y) t r%2=1) : pop P t r%2=1 := by
  have h := Gap.add P b u
  have i := Gap.add (duo a c P x y) b u
  have ⟨w,v,j,p,q,_⟩ := g
  have := duoCount p q (by omega) w (by omega) (by omega) j d c
  have := g.left (c:=c) b u d (by omega)
  omega

abbrev won (a c : Nat) (P : Board) := ¬Loss a c off P

theorem solve (I : Mark) (s : ∀ P, I P → (∀ z, P z → z<4*a) ∧ Hall.AFree a c P ∧
    ∀ x, a≤x → P x → Hall.Answer a c I (cut a c P x)) (h : I P) : Loss a c off P := by
  induction e : count P (4*a) using Nat.strongRecOn generalizing P with
  | ind _ ih =>
    obtain ⟨b,z,m⟩ := s P h
    refine recursion.mpr ⟨fun u => u,?_⟩
    rintro ⟨x,p,l⟩
    by_cases u : x<a
    · exact z x u ⟨p,l⟩
    rcases m x (by omega) p with t|⟨y,q,k⟩
    · exact t l
    exact Hall.done q (ih _ (Nat.lt_trans (dropSize a c q (4*a) (b _ q.1))
      (e ▸ dropSize a c p _ (b _ p))) k rfl) l

theorem again {I : Mark} (p : P x) (q : P y) (e : x≠y) (u : y<x+a) (v : x<y+a)
    (d : z=x ∨ z=y) (w : I (duo a c P x y)) : Hall.Answer a c I (cut a c P z) := by
  rcases d with rfl|rfl
  · exact .inr ⟨y,survives q e.symm u,w⟩
  exact .inr ⟨x,survives p e v,by change I (duo a c P z x); rwa [swapped]⟩

end
end NearPass.Anchor
