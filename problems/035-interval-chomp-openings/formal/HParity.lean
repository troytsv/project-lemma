import HToggle
namespace EvenH
open Interval Layers
open EvenBase (triple)
noncomputable section
variable {a c r d x y b i j l k t v z n : Nat} {P Q : Board}

theorem evenBot (g : Frame a c r d) (m : ¬triple a P)
    (e : low a r P%2≠high a r P%2) (b : bot a P%2=0) : gives a c r P := by
  by_cases t : low a r P%2=1
  · obtain ⟨i,_,h,p⟩ := popPoint (show low a r P≠0 by omega)
    have := ld g.toRange h p
    have := intact (a:=a) (P:=P) i c
    exact ⟨a+i,p,mt (sameGuard g (.inr (by omega))).mp m,.inl ⟨by omega,by omega,by omega⟩⟩
  obtain ⟨i,l,h,p⟩ := popPoint (show high a r P≠0 by omega)
  have := hd g.toRange l h p
  have := intact (a:=a) (P:=P) i c
  exact ⟨a+i,p,mt (sameGuard g (.inr (by omega))).mp m,.inl ⟨by omega,by omega,by omega⟩⟩

theorem oddBot (g : Frame a c r d) (s : Wings a c r d P) (m : ¬triple a P)
    (e : low a r P%2=0 ∨ high a r P%2=0) (b : bot a P%2=1) : gives a c r P := by
  have := g.eq; have := g.len; have := g.width; have := g.four
  have := g.even; have := g.dEven
  by_cases l : low a r P≠0 ∧ high a r P%2=0
  · obtain ⟨p,t,h⟩ := lowKill g s l.1
    have := bd (a:=a) (by omega) p c
    exact ⟨0,p,mt (sameGuard g (.inl (by omega))).mp m,.inl ⟨by omega,by omega,by omega⟩⟩
  by_cases u : high a r P≠0
  · obtain ⟨p,t,h⟩ := highKill g s u
    have := bd (a:=a) (by omega) p c
    exact ⟨c-1,p,mt (sameGuard g (.inl (by omega))).mp m,.inl ⟨by omega,by omega,by omega⟩⟩
  have low0 : low a r P=0 := by omega
  have k : ∃ x, x<a ∧ P x ∧ ¬triple a (cut a c P x) := by
    by_cases p : pop P 0 d≠0
    · obtain ⟨x,_,j,q⟩ := popPoint p
      exact ⟨x,by omega,q,mt (sameGuard g (.inl (by omega))).mp m⟩
    have h := takeEnd g s m (by omega)
    exact ⟨a-1,by omega,h.1,h.2.1⟩
  obtain ⟨x,f,p,xs⟩ := k
  have := bd f p c
  refine ⟨x,p,xs,.inl ⟨by omega,?_,?_⟩⟩
  · have q : low a r (cut a c P x)=0 := pop0 (fun z m n w =>
      (Nat.ne_of_gt (contains m n (show T a P z from w.1))) low0)
    omega
  have q : high a r (cut a c P x)=0 := pop0 (fun z m n w =>
    u (Nat.ne_of_gt (contains m n (show T a P z from w.1))))
  omega

end
end EvenH
