import HStable
namespace EvenH
open Interval Layers
open EvenBase (triple)
noncomputable section
variable {a c r d x y b i j l k t v z n : Nat} {P Q : Board}

def gives (a c r : Nat) (P : Board) :=
  ∃ x, P x ∧ ¬triple a (cut a c P x) ∧ criterion a r (cut a c P x)

theorem lowKill (g : Frame a c r d) (s : Wings a c r d P) (m : low a r P≠0) :
    P 0 ∧ low a r (cut a c P 0)=0 ∧ high a r (cut a c P 0)=high a r P := by
  obtain ⟨i,_,h,p⟩ := popPoint m
  have := g.eq; have := g.len; have := g.width; have := g.four
  have := g.even; have := g.dEven
  refine ⟨force g s.row p (by omega) (by omega) (by omega) (by omega) (by omega),pop0 ?_,popEq ?_⟩
  · intro z b d p; have := (hitLow g.toRange (by omega) d).mp p; omega
  intro z l u; rw [hitHigh g.toRange (by omega) (by omega) l u]
  exact and_iff_left (by omega)

theorem highKill (g : Frame a c r d) (s : Wings a c r d P) (m : high a r P≠0) :
    P (c-1) ∧ low a r (cut a c P (c-1))=low a r P ∧ high a r (cut a c P (c-1))=0 := by
  obtain ⟨i,l,h,p⟩ := popPoint m
  have := g.eq; have := g.len; have := g.width; have := g.four
  have := g.even; have := g.dEven
  refine ⟨force g s.row p h (by omega) (by omega) (by omega) (by omega),popEq ?_,pop0 ?_⟩
  · intro z _ v; rw [hitLow g.toRange (by omega) v]
    refine ⟨fun u => u.1,fun u => ⟨u,?_⟩⟩
    have := s.separate z v u i l h p; omega
  intro z l u w; have := (hitHigh g.toRange (by omega) (by omega) l u).mp w; omega

theorem endCount (g : Frame a c r d) (s : Row a c d P) :
    bot a P = pop P 0 d + bit P (a-3)+bit P (a-2)+bit P (a-1) := by
  have := g.eq; have := g.len; have := g.width; have := g.four
  have := g.even; have := g.dEven
  have e : pop P d (a-3)=0 := by
    apply pop0; intro z l h p
    have := s.1 _ p; unfold deck hole at this; omega
  have h : pop P (a-3) a=bit P (a-3)+bit P (a-2)+bit P (a-1) := by
    have eq : a-3+1+1+1=a := by omega
    conv => lhs; arg 3; rw [←eq]
    rw [pop,pop,pop,pop0 (by intro; omega),ite_eq_left (by omega),
      ite_eq_left (by omega),ite_eq_left (by omega)]
    rw [show a-3+1+1=a-1 by omega,show a-3+1=a-2 by omega,Nat.zero_add]
  unfold bot
  rw [Gap.add _ (j:=d) (by omega) (by omega),Gap.add _ (l:=d) (j:=a-3)
    (by omega) (by omega),e,h]
  omega

theorem oddEnd (g : Frame a c r d) (s : Wings a c r d P) (m : ¬triple a P)
    (h : bot a P%2≠pop P 0 d%2) :
    P (a-1) ∧ ¬P (a-2) ∧ ¬P (a-3) := by
  have := endCount g s.row
  have w := s.missing
  unfold triple at m
  rcases digit P (a-3) with ⟨u,v⟩|⟨u,v⟩ <;>
    rcases digit P (a-2) with ⟨y,z⟩|⟨y,z⟩ <;>
    rcases digit P (a-1) with ⟨b,e⟩|⟨b,e⟩ <;>
    simp [v,z,e] at w m ⊢ <;> omega

theorem takeEnd (g : Frame a c r d) (s : Wings a c r d P) (m : ¬triple a P)
    (h : bot a P%2≠pop P 0 d%2) :
    P (a-1) ∧ ¬triple a (cut a c P (a-1)) ∧
      ∀ j, j<a → (T a (cut a c P (a-1)) j ↔ T a P j) := by
  have := g.eq; have := g.len; have := g.width; have := g.four
  have := g.even; have := g.dEven
  obtain ⟨w,y,x⟩ := oddEnd g s m h
  refine ⟨w,?_,?_⟩
  · exact fun f => x (f.2.mpr (fun q => y q.1)).1
  intro j k
  refine ⟨fun u=>u.1,fun u=>⟨u,?_⟩⟩
  intro e
  have := ((g.compare (by omega) k).mp e).1
  exact y (force (x:=a-2) g s.row u k (by omega) (by omega) (by omega) (by omega))

end
end EvenH
