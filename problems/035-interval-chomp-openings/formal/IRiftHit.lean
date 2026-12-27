import IRift
namespace Isle
open Interval Layers EvenH
noncomputable section
variable {a c r d x y b i j l k t v z n m s q u w p : Nat} {P Q : Board}

theorem Rift.second (g : Zone a c r d m s) (b : Rift a c r d s i P)
    (l : s<j) (h : j<r) (p : T a P j) : weak a c s (cut a c P (a+j)) := by
  have := g.eq; have := g.len; have := g.wideI; have := g.big
  have := g.even; have := g.par; have := g.step; have := g.band
  have := b.large; have := b.small; have := (b.mark _ l h).mp p
  have k := b.cost g
  have v : hcount a r s (cut a c P (a+j))+1=hcount a r s P :=
    popDrop l h p (fun _ _ v=>topMove (by omega) (by omega))
  refine ⟨d-m,by omega,((b.hole g l h).smallTest g (by omega)).mpr ?_⟩
  unfold smallTest
  rw [bit1 (show cut a c P (a+j) (2*a) from ⟨b.pin,by unfold D; omega⟩),ite_eq_right (by omega)]
  have t : ds a (cut a c P (a+j)) (d-m-m) (d-m)=0 := by
    apply pop0; intro z u w q
    have := b.ceiling g _ q.1; have := q.2; unfold D at this; omega
  omega

theorem Rift.after (g : Zone a c r d m s) (b : Rift a c r d s i P)
    (l : 2*a+s≤x) : Rift a c r d s i (cut a c P x) := by
  have := g.eq; have := g.len; have := g.wideI; have := g.big
  have := g.even; have := g.par; have := g.step; have := g.band
  exact ⟨b.down g l,b.large,b.small,(before (by omega)).mpr b.pin,
    fun j v h=>(before (by omega)).trans (b.mark j v h)⟩

def tight (a s m : Nat) (P : Board) := ds a P (s-1-m) (s-1)%2=1

theorem Rift.D (g : Zone a c r d m s) (b : Rift a c r d s i P)
    (q : tight a s m P) (l : 3*a+(i-m)≤x) (u : x<3*a+(s-1)) (p : P x) :
    weak a c s (cut a c P x) := by
  have := g.eq; have := g.len; have := g.wideI; have := g.big
  have := g.even; have := g.par; have := g.step; have := g.band
  have := b.large; have := b.small
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 3*a≤x by omega)
  rw [(b.after g (by omega)).stop g]
  have w : ds a (cut a c P (3*a+j)) (s-1-m) (s-1)+1=ds a P (s-1-m) (s-1) :=
    popDrop (P:=E3 a P) (x:=j) (by omega) (by omega) p
      (by intro z v w; exact and_congr_right fun _=>by unfold D; omega)
  unfold tight at q; omega
end
end Isle
