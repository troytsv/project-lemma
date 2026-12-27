module

public import Lemma034.CardLabels

@[expose] public section

namespace Chomp.Circuit
open Numbers Series Fan Exchange Box Spikes Actual Fence Garden
variable {S U V A B C D W : Pool} {m N x y i j k p q r n : Nat}
variable {L H I J R : List Nat} {f g w : Nat → Nat}
theorem Balance.inter (b : Balance S N f g w) (l : Valid L) :
    (fun p => support S (see f L) p ∧ see g ink p) = see g (keep L ink) := by
  funext p
  apply propext
  constructor
  · rintro ⟨⟨_,_,⟨j,a,rfl⟩,u⟩,i,t,rfl⟩
    have := ((b.under i t).2 j (l.2 j a)).mp u
    exact ⟨i,keep_mem.mpr ⟨by rwa [this],t⟩,rfl⟩
  rintro ⟨i,t,rfl⟩
  obtain ⟨a,t⟩ := keep_mem.mp t
  exact ⟨⟨(b.under i t).1,_,⟨i,a,rfl⟩,((b.under i t).2 i (l.2 i a)).mpr rfl⟩,
    i,t,rfl⟩

theorem liftHit (l : Valid L) (e : support S (see f L) p) :
    support S (see f tags) p :=
  ⟨e.1,by obtain ⟨i,t,c⟩ := e.2; exact ⟨i,see_mono l.2 _ t,c⟩⟩

theorem Balance.parity (b : Balance S N f g w) (l : Valid L) :
    num N (support S (see f L))%2=hue L := by
  let P := support S (see f L)
  let T := fun p => p<N ∧ P p ∧ ¬see g ink p
  let Q := fun i j => w i=j ∧ w j=i
  have pr : paired T Q := by
    refine ⟨?_,fun _ _ u => And.symm u,fun _ _ _ _ _ _ u v => u.1.symm.trans v.1⟩
    rintro i ⟨e,h,n⟩
    obtain ⟨a,_,t,y,c,v⟩ := b.mates i e (liftHit l h) n
    obtain ⟨_,_,⟨j,u,rfl⟩,r⟩ := h
    exact ⟨w i,⟨a,⟨c,_,⟨j,u,rfl⟩,(v j (l.2 j u)).mp r⟩,y⟩,rfl,t⟩
  have par := twins pr (N:=N) (fun _ a => a.1)
    (fun i a z => (b.mates i a.1 (liftHit l a.2.1) a.2.2).2.1 z.1)
  have eq : num N T=num N (fun p => P p ∧ ¬see g ink p) :=
    counted fun _ h => ⟨And.right,fun a => ⟨h,a⟩⟩
  have tot := splitNum N (support S (see f L)) (see g ink)
  rw [b.inter l,(b.pos.sub (fun i a => (keep_mem.mp a).2)).size (l.keep_ok ink).1] at tot
  change (keep L ink).length+num N (fun p => P p ∧ ¬see g ink p)=num N P at tot
  change num N P%2=(keep L ink).length%2
  omega
end Chomp.Circuit
