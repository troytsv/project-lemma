import RotorBoardOrder
import TinyNineSpec
namespace Interval.Crank
open Rotor (Form Fits cap clipped Cropped cap_bounds cap_le cap_self row_lt row_mono)
noncomputable section
variable {F:Form} {a k b t i j p q r : Nat} {H : Nat → Nat} {P : Board}
variable {L : Nat → (Nat → Nat) → Prop}
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000

theorem square_all (ha:Fits F a) (hc:F.c=9) (hi:i<a) :
    Physical.Board a F.c (q*a+i-7) ↔ live a q i := by
  have :=ha.1
  unfold Physical.Board live
  rw [←Physical.monoid ha.region.2.1, member ha.region]
  rcases (show q=0 ∨ q=1 ∨ q=2 ∨ 3≤q by omega) with rfl|rfl|rfl|l
  · rw [Nat.zero_mul];omega
  · rw [Nat.one_mul];omega
  · omega
  have :=Nat.mul_le_mul_right a l
  omega

theorem square (ha:Fits F a) (hc:F.c=9) (_l:1≤q) (hi:i<a) :
    Physical.Board a F.c (q*a+i-7) ↔ live a q i := square_all ha hc hi

/-- The subtraction never truncates for positive rows. -/
theorem removal (ha:Fits F a) (hc:F.c=9) (l:1≤q) (m:1≤p) (hi:i<a) (hj:j<a) :
    D a F.c (q*a+i-7) (p*a+j-7) ↔ q+cap F a i j ≤ p := by
  have :=ha.1
  have :=Nat.mul_le_mul_right a l
  have :=Nat.mul_le_mul_right a m
  rw [←Rotor.removal ha hi hj];unfold D;omega

/-- Any shifted legal cell has legal descendants at the first row it removes
    in each column and at every higher row. -/
theorem descendant (ha:Fits F a) (hc:F.c=9) (hi:i<a) (hj:j<a)
    (z:live a q i) (bound:q+cap F a i j ≤ p) : live a p j := by
  have :=z.1
  have r:=(square_all ha hc hi).mpr z
  have d:=(removal ha hc this (show 1≤p by omega) hi hj).mpr bound
  apply (square_all ha hc hj).mp
  unfold Physical.Board at r ⊢
  rw [←Physical.monoid ha.region.2.1,member ha.region] at r ⊢
  unfold D at d;omega

theorem coords (ha:Fits F a) (x:Nat) : ∃ q i,i<a ∧ x=q*a+i-7 := by
  refine ⟨(x+7)/a,(x+7)%a,Nat.mod_lt _ ha.pos,?_⟩
  rw [Nat.mul_comm,Nat.div_add_mod];omega

theorem Good.play (ha:Fits F a) (hc:F.c=9) (ok:Good F a k H)
    (u:i<a) (e:live a q i) :
    Good F a (min k q) (clipped F a q i H) := by
  rcases ok with ⟨kl,ku,room,base,⟨z,w,b,d⟩,sync⟩
  have :=e.1
  refine ⟨by omega,by omega,?_,?_,?_,?_⟩
  · intro j v
    have :=room _ v
    have :=cap_le (F:=F) (a:=a) (i:=i) (j:=j)
    unfold clipped;omega
  · intro j v
    unfold clipped
    rcases Nat.le_total (H j) (q + cap F a i j) with l|l
    · rw [show min (H j) (q+cap F a i j)=H j by omega];exact base j v
    rw [show min (H j) (q+cap F a i j)=q+cap F a i j by omega];exact descendant ha hc u v e (Nat.le_refl _)
  · by_cases h:k≤q
    · refine ⟨z,w,?_,by intro p;exact d (by omega)⟩
      unfold clipped;omega
    refine ⟨i,u,?_,by intros;omega⟩
    have :=room _ u
    unfold clipped;rw [cap_self];omega
  intro x y lt hi
  obtain ⟨f,g⟩:=sync x y lt hi
  obtain ⟨v,r⟩:=cap_bounds ha u lt hi
  unfold clipped;omega

theorem Represents.play (ha:Fits F a) (hc:F.c=9) (rep:Represents F a P H)
    (l:1≤q) (hi:i<a) :
    Represents F a (cut a F.c P (q*a+i-7)) (clipped F a q i H) := by
  intro p j hj
  unfold cut clipped
  rw [rep p j hj]
  by_cases r:1≤p
  · rw [removal ha hc l r hi hj]
    exact ⟨fun ⟨⟨v,y⟩,z⟩=>⟨v,by omega⟩,fun ⟨v,y⟩=>⟨⟨v,by omega⟩,by omega⟩⟩
  unfold live;omega

private theorem play_on (ha:Fits F a) (hc:F.c=9) (rule : WordRule F a L)
    (ok:Good F a k H) (rep:Represents F a P H) (n:Nat) (top:∀ x,P x→x<n) :
    Loss a F.c off P ↔ L k H := by
  induction d:count P n using Nat.strongRecOn generalizing P k H with
  | ind _ ih =>
  have smaller {q i} (u:i<a) (p:P (q*a+i-7)) :
      Loss a F.c off (cut a F.c P (q*a+i-7)) ↔ L (min k q) (clipped F a q i H) := by
    have e:=((rep _ _ u).mp p).1
    have dec:=size_down (Q:=cut a F.c P (q*a+i-7)) (fun _ t=>t.1) p
      (fun t=>t.2 (.inl rfl)) n (top _ p)
    exact ih _ (d ▸ dec) (ok.play ha hc u e) (rep.play ha hc e.1 u) (fun _ t=>top _ t.1) rfl
  rw [recursion,rule _ _ ok,and_iff_right (show ¬off P from id)]
  apply not_congr
  constructor
  · rintro ⟨x,p,r⟩
    obtain ⟨q,i,u,rfl⟩:=coords ha x
    obtain ⟨e,v⟩:=(rep _ _ u).mp p
    have :=ok.2.2.1 _ u
    exact ⟨q,i,e.1,by omega,u,e,v,(smaller u p).mp r⟩
  rintro ⟨q,i,_,_,u,e,v,r⟩
  have p:=(rep q i u).mpr ⟨e,v⟩
  exact ⟨_,p,(smaller u p).mpr r⟩

theorem loss_iff (ha:Fits F a) (hc:F.c=9) (rule : WordRule F a L) (ok:Good F a k H)
    (rep:Represents F a P H) : Loss a F.c off P ↔ L k H := by
  apply play_on ha hc rule ok rep ((k+3)*a)
  intro x p
  obtain ⟨q,i,u,rfl⟩:=coords ha x
  have :=(rep _ _ u).mp p
  have :=ok.2.2.1 _ u
  have :=row_lt (j:=0) u (show q<k+3 by omega)
  omega

#print axioms square_all
#print axioms removal
#print axioms loss_iff
end
end Interval.Crank
