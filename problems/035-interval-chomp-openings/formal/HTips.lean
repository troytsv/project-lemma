import HCanopy
namespace EvenH
open Interval Layers
open EvenBase (triple)
noncomputable section
variable {a c r d x y b i j l k t v z n : Nat} {P Q : Board}
variable {m s q : Nat}

theorem tipCount (g : FieldG a c r d m s) (h : i<m) :
    tips a m (cut a c P i)=spanT a m i P := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  apply Gap.intervalPop P _ (by omega) (by omega)
  intro y l u; exact and_congr_right fun _=>by unfold D; omega

theorem tipDrop (g : FieldG a c r d m s) (q : P x) (l : 2*a-m≤x) (h : x<2*a+m) :
    tips a m (cut a c P x)+1=tips a m P := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  apply popDrop l h q
  intro y t u; exact and_congr_right fun _=>by unfold D; omega

theorem Rdrop (g : FieldG a c r d m s) (p : P x) (h : ring d m x) :
    Rn d m (cut a c P x)+1=Rn d m P := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  apply popDrop h.1 h.2 p
  intro y t u; exact and_congr_right fun _=>by unfold D; omega

theorem Rkeep (g : FieldG a c r d m s) (w : x<m ∨ d+2≤x) :
    Rn d m (cut a c P x)=Rn d m P := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  apply popEq; intro y t u; exact and_iff_left (by unfold D; omega)

theorem Dome.noTip (g : FieldG a c r d m s) (f : Dome a c d m i z P)
    (h : ring d m x) : tips a m (cut a c P x)=0 := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have := f.valid
  refine pop0 ?_
  intro y l _ u
  exact u.2 (rowsForce g f.valid h ((f.roof y u.1).resolve_left (by omega)))

theorem Dome.fullR (g : FieldG a c r d m s) (f : Dome a c d m i z P)
    (w : tips a m P ≠ 0) : ∀ j, ring d m j → P j := by
  obtain ⟨x,l,_,p⟩ := popPoint w
  exact fun _ v => f.forceR g p l v

theorem tipLess (w : tips a m P = 0) : tips a m (cut a c P x)=0 := by
  apply pop0
  intro y l h p; exact Nat.ne_of_gt (contains l h p.1) w

theorem ringTake (g : FieldG a c r d m s) (f : Dome a c d m i z P)
    (t : Rn d m P≠0 ∨ tips a m P≠0) : ∃ x, ring d m x ∧ P x := by
  rcases t with q|q
  · obtain ⟨x,l,h,p⟩ := popPoint q; exact ⟨x,⟨l,h⟩,p⟩
  have := g.room
  have v : ring d m (2*m) := ⟨by omega,by omega⟩
  exact ⟨2*m,v,f.fullR g q _ v⟩

theorem Rstep (g : FieldG a c r d m s) (h : i<m) :
    Rn d m (cut a c P i)=Rn d m P := Rkeep g (.inl h)

theorem crownRight (g : FieldG a c r d m s) (f : Crown a c d m P)
    (l : d+2≤x) (h : a+m<x) : Crown a c d m (cut a c P x) := by
  have := g.room
  exact ⟨f.row.cutAt (Nat.zero_le _),fun j u=>(before (by omega)).mpr (f.full _ u),
    (before (by omega)).mpr f.pin,fun j v w=>(before (by omega)).mpr (f.band j v w)⟩

end
end EvenH
