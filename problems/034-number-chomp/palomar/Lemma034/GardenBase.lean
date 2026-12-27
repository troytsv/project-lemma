module

public import Lemma034.GardenDamage

@[expose] public section

namespace Chomp.Garden
open Numbers Series Fan Exchange Box Spikes Actual Fence
variable {S U V A B C D E F G H W L P Q : Pool} {m N x y p q i j k z t h a b : Nat}
def BaseOK (S U W C D : Pool) (N : Nat) :=
  ∃ E F, Stand S U W C D E F N ∧ num N (low S U)%2=0 ∧ num N E%2=0 ∧ num N F%2=0

def Rescue (S U W C D : Pool) (N : Nat) :=
  ∃ x, safe U x ∧ BaseOK S (remove S U x) W C D N

theorem Stand.swap (v : Stand S U W C D E F N) : Stand S U W D C F E N :=
  ⟨v.d,v.r,fun i => (v.h i).trans (or_congr Iff.rfl or_comm),v.f,v.c⟩

theorem BaseOK.swap (u : BaseOK S U W C D N) : BaseOK S U W D C N := by
  obtain ⟨E,F,v,q,a,b⟩ := u
  exact ⟨F,E,v.swap,q,b,a⟩

theorem Rescue.swap (u : Rescue S U W C D N) : Rescue S U W D C N := by
  obtain ⟨x,w,t⟩ := u
  exact ⟨x,w,t.swap⟩

def pivot (S C W D : Pool) := ∃ p, Atom S p ∧ clears S C p ∧ ignores S (un W D) p

namespace Stand
variable (v : Stand S U W C D E F N)
include v

theorem dry (g : Numerical S m) (x : Nat) (e : ¬underTop S W x)
    (f : ¬underTop S F x) : Stand S (remove S U x) W C D (remove S E x) F N := by
  have k := v.h.cut x
  rw [nocut e,nocut f] at k
  exact ⟨v.d.cut g _,v.r.cut _,k,fun i h => v.c i h.1,v.f⟩

theorem upper (g : Numerical S m) (wc : apart W C) (cd : apart C D) (a : E x) :
    Stand S (remove S U x) W C D (remove S E x) F N := by
  have k := v.h.cut x
  rw [top_alt v.h.e v.h.w v.r (wc.sub v.c).symm a,
    top_alt v.h.e v.h.f v.r ((cd.sub v.f).symm.sub v.c).symm a] at k
  exact ⟨v.d.cut g _,v.r.cut _,k,fun i h => v.c i h.1,v.f⟩

theorem clearL (g : Numerical S m) (l : pivot S C W D) (a : num N E≠0) (b : num N F%2=0)
    (u : num N (low S U)%2=1) : Rescue S U W C D N := by
  obtain ⟨p,w,h,y⟩ := l
  obtain ⟨x,_,t⟩ := Fan.nonempty a
  have v' := visible v.d v.h.e ⟨w,x,t,h _ (v.c _ t)⟩
  have z := v.dry g p (fun ⟨i,j,k⟩ => y i (.inl j) k)
    (fun ⟨i,j,k⟩ => y i (.inr (v.f i j)) k)
  have := v.d.lost g v'
  have := (h.sub v.c).null (N:=N)
  exact ⟨p,⟨v'.2,w.1.2⟩,_,_,z,by omega,by omega,b⟩

theorem fixL (g : Numerical S m) (l : pivot S C W D) (wc : apart W C) (cd : apart C D)
    (a : num N E%2=1) (b : num N F%2=0) : Rescue S U W C D N := by
  by_cases h : num N (low S U)%2=1
  · exact v.clearL g l (by omega) b h
  obtain ⟨x,_,u⟩ := Fan.nonempty (N:=N) (U:=E) (by omega)
  have r := v.h.e _ u
  have z := target_move g v.d v.r v.h.e u
  exact ⟨x,r.1,_,_,v.upper g wc cd u,by rw [lower_unchanged g v.d r];omega,by omega,b⟩

theorem down (g : Numerical S m) (q : Pattern S W C D N) (a : num N E%2=0)
    (b : num N F%2=0) (u : num N (low S U)%2=1) : Rescue S U W C D N := by
  by_cases h : num N E≠0
  · exact v.clearL g q.left h b u
  by_cases j : num N F≠0
  · exact (v.swap.clearL g q.right j a u).swap
  have k : ∃ i, low S U i ∧ ¬underTop S W i := by
    apply Classical.byContradiction
    intro bad
    have s : num N (low S U) = num N (support S W) :=
      counted fun i _ => ⟨fun t => ⟨t.1,Classical.byContradiction fun e => bad ⟨i,t,e⟩⟩,
        visible v.d v.h.w⟩
    have := q.even
    omega
  obtain ⟨p,r,e⟩ := k
  have miss : ¬underTop S F p := fun ⟨i,f,_⟩ => j fun t =>
    no_value f (v.d.bd (v.h.f _ f).1.1) t
  have miss' : ¬underTop S E p := fun ⟨i,f,_⟩ => h fun t =>
    no_value f (v.d.bd (v.h.e _ f).1.1) t
  have z := v.dry g p e miss
  rw [nocut miss'] at z
  have := v.d.lost g r
  exact ⟨p,⟨r.2,r.1.1.2⟩,_,_,z,by omega,a,b⟩

end Stand

end Chomp.Garden
