import LastFrontStep
namespace EvenG.LastFront
open Interval Layers EvenH
noncomputable section
variable {a c m i j h t x z : Nat} {P : Board}

theorem lowCount {l r : Nat} (u : r≤a) (p : P x) :
    pop (cut a c P x) l r + (if l≤x ∧ x<r then 1 else 0)=pop P l r := by
  split
  · rename_i h
    exact popDrop h.1 h.2 p (fun z _ _=>and_congr_right fun _=>by unfold D;omega)
  rw [Nat.add_zero]
  exact popEq (fun z _ _=>and_iff_left (by unfold D; omega))

theorem smallCount (e : Edge a c m) (v : small a m j x) (p : P x) :
    bulk a m j (cut a c P x)+1=bulk a m j P := by
  have := e.eq; have := e.small
  have l := lowCount (a:=a) (c:=c) (l:=j+1) (r:=m-2) (by omega) p
  have r := lowCount (a:=a) (c:=c) (l:=2*m-2) (r:=2*m+2) (by omega) p
  have k : J a (cut a c P x)+(if x=a-1 then 1 else 0)=J a P := by
    unfold J
    split
    · subst x
      rw [bit1 p,bit0 (show ¬cut a c P (a-1) (a-1) from fun q=>q.2 (.inl rfl))]
    unfold bit
    rw [propext (show cut a c P x (a-1) ↔ P (a-1) from and_iff_left (by unfold D;omega))]
    rfl
  unfold small at v
  unfold bulk
  split at l <;> split at r <;> split at k <;> split <;> omega

theorem highCount (e : Edge a c m) (v : high a m i x) (p : P x) :
    bulk a m j (cut a c P x)=bulk a m j P ∧ tips a m i (cut a c P x)+1=tips a m i P := by
  have := e.eq; have := e.small
  unfold high at v
  refine ⟨?_,popDrop v.1 v.2 p (fun z _ _=>and_congr_right fun _=>by unfold D;omega)⟩
  unfold bulk J
  rw [show bit (cut a c P x) (a-1)=bit P (a-1) by
      unfold bit; rw [propext (show cut a c P x (a-1) ↔ P (a-1) from before (by omega))],
    show pop (cut a c P x) (j+1) (m-2) = pop P (j+1) (m-2) from
      popEq (fun _ _ _=>before (by omega)),
    show pop (cut a c P x) (2*m-2) (2*m+2) = pop P (2*m-2) (2*m+2) from
      popEq (fun _ _ _=>before (by omega))]

theorem tipEmpty (n : tips a m i P=0) : tips a m i (cut a c P x)=0 := by
  by_cases z : tips a m i (cut a c P x)=0
  · exact z
  obtain ⟨y,l,u,p⟩ := popPoint z
  have := monoPop (l:=2*a-m+i) P (show y+1≤2*a+i by omega)
  rw [pop,ite_eq_left l,bit1 p.1] at this
  unfold tips at n
  omega

namespace Pocket
variable (e : Edge a c m) (b : Pocket a c m i j h P)
include e b
theorem lowQuiet (u : x<m-2) (d : j<x) (v : h≤x ∨ x=j+1) :
    ¬wake a (2*m) m (cut a c P x) := by
  have := b.lt; have := b.le; have := b.bound; have := e.eq
  by_cases g : P (a-1)
  · rw [second e (b.hole e g) u]
    rcases v with v|v
    · rw [show min x h=h by omega]; have := b.odd e g; omega
    rw [show min x h=j+1 by omega,Wn,
      popSingle (x:=a+j) (by omega) (by omega) b.hit]
    · omega
    intro z l u p
    by_cases k : z=a+j
    · exact k
    exact False.elim (b.beforeW (z-a) (by omega) (by rwa [show a+(z-a)=z by omega]))
  obtain ⟨_,r⟩ := b.absent e g
  exact lone.silent ⟨⟨r.1,by unfold D;omega⟩,fun t l v p=>r.2 t l v p.1⟩

theorem finalQuiet (z : j=0) (u : h=1) : ¬wake a (2*m) m (cut a c P (a-1)) := by
  have := e.eq; have := e.small
  subst j; subst h
  exact lone.silent ⟨⟨b.hit,by unfold D;omega⟩,fun t l v p=>b.last e t l v p.1⟩
end Pocket
end
end EvenG.LastFront
