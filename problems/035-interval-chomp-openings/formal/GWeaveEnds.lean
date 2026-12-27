import GWeaveRight
namespace EvenG
open Interval Layers EvenH
noncomputable section
variable {a c r d x y b i j l k t v z n m s q u w p : Nat} {P Q : Board}

theorem Weave.trim (g : F a c r d m s) (b : Weave a c r d m t v w P)
    (l : a-3≤x) (h : x<a) (p : P x)
    (h' : y<a) (q : P y) (e : y≠x)
    (eq : r+k=min (r+w) (min x y)) (size : limits d m t v k)
    (ends1 : ends a m k (duo a c P x y)) : returnTo a c r d m P x := by
  have := g.len; have := g.eq; have := g.width; have := g.big; have := g.step
  have := b.size.2.1; have := b.size.2.2.1; have := b.size.2.2.2.1
  refine b.paired g h p h' q e size rfl ?_ ends1
  intro j u; unfold strip D; omega

theorem trimData (g : F a c r d m s) (sz : limits d m t v w)
    (lo : a-3≤x) (hi : x<r+w) (z : (min (r+w) x-(r+v))%2=1) :
    x+2=r+w ∧ limits d m t v (w-2) := by
  have := g.eq; have := g.step
  obtain ⟨h,l,v0,u,o,p0,u1⟩ := sz
  rw [Nat.min_eq_right (by omega)] at z
  have eq : x+2=r+w := by omega
  exact ⟨eq,h,l,by omega,by omega,o,by omega,u1⟩

theorem Weave.trimEnd (g : F a c r d m s) (b : Weave a c r d m t v w P)
    (l : a-3≤x) (h : x<a) (p : win a c d m P x) : returnTo a c r d m P x := by
  have := g.eq; have := g.big; have := g.width; have := g.step
  have z := b.tailParity g l h p
  have u := p.1
  rcases b.last with ⟨w0,a0,a1,a2⟩|⟨w0,a0,a1,a2⟩|⟨w0,a0,a1,a2⟩|⟨w0,a0,y⟩
  · obtain ⟨eq,sz⟩ := trimData g b.size l (by omega) z
    have := show x=a-2 by omega
    rw [w0] at sz
    refine b.trim g l h u (by omega) a2 (by omega) (k:=m-2) (by omega)
      sz (.inr (.inl ⟨rfl,?_,?_,?_⟩))
    · exact ⟨⟨a0,by unfold D; omega⟩,by unfold D; omega⟩
    · exact fun q=>q.1.2 (.inl (by omega))
    exact fun q=>q.2 (.inl rfl)
  · have t0 : x≠a-2 := by rintro rfl; contradiction
    have t1 : x≠a-1 := by rintro rfl; contradiction
    have := (trimData g b.size l (by omega) z).1; omega
  · have t1 : x≠a-1 := by rintro rfl; contradiction
    obtain ⟨eq,sz⟩ := trimData g b.size l (by omega) z
    have := show x=a-3 by omega
    rw [show w-2=m-3 by omega] at sz
    refine b.trim g l h u (by omega) a1 (by omega) (k:=m-3) (by omega)
      sz (.inr (.inr (.inr ⟨rfl,?_,?_⟩)))
    · exact fun q=>q.1.2 (.inl (by omega))
    exact ⟨fun q=>False.elim (q.2 (.inl rfl)),fun q=>False.elim (a2 q.1.1)⟩
  have t0 : x≠a-3 := by rintro rfl; contradiction
  obtain ⟨j,q,u0⟩ : ∃ j, P j ∧ ((x=a-2 ∧ j=a-1) ∨ (x=a-1 ∧ j=a-2)) := by
    by_cases e : x=a-2
    · subst x; exact ⟨_,y.mp u,.inl ⟨rfl,rfl⟩⟩
    have w : x=a-1 := by omega
    subst x; exact ⟨_,y.mpr u,.inr ⟨rfl,rfl⟩⟩
  refine b.trim g l h u (by omega) q (by omega) (by omega) b.size
    (.inr (.inr (.inr ⟨w0,fun v=>a0 v.1.1,?_⟩)))
  constructor
  · intro p
    rcases u0 with ⟨e,_⟩|⟨_,e⟩
    · exact False.elim (p.1.2 (.inl e))
    exact False.elim (p.2 (.inl e))
  intro p
  rcases u0 with ⟨_,e⟩|⟨e,_⟩
  · exact False.elim (p.2 (.inl e))
  exact False.elim (p.1.2 (.inl e))

end
end EvenG
