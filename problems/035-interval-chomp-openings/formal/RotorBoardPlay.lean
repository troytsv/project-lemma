import RotorBoardOrder
namespace Interval.Rotor
noncomputable section
variable {F:Form} {a k b t i j p q r : Nat} {H : Nat → Nat} {P : Board}
variable {L : Nat → (Nat → Nat) → Prop}
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000

theorem Good.play (ha:Fits F a) (ok:Good F a k H)
    (l:1≤q) (u:i<a) (legal:q=1→i+F.c≤a) :
    Good F a (min k q) (clipped F a q i H) := by
  rcases ok with ⟨kl,ku,room,base,⟨z,w,b,d⟩,sync⟩
  refine ⟨by omega,by omega,?_,?_,?_,?_⟩
  · intro j v
    have :=room _ v
    have :=cap_le (F:=F) (a:=a) (i:=i) (j:=j)
    unfold clipped;omega
  · intro j v e g
    have :=room _ v
    have :=base j v
    have c:q=1 → 0<cap F a i j:=fun r=>cap_pos (by omega)
    unfold clipped;omega
  · by_cases h:k≤q
    · refine ⟨z,w,?_,by intro p;exact d (by omega)⟩
      unfold clipped;omega
    refine ⟨i,u,?_,by intros;omega⟩
    have :=room _ u
    unfold clipped;rw [cap_self];omega
  intro x y lt hi
  obtain ⟨f,g⟩:=sync x y lt hi
  obtain ⟨v,w⟩:=cap_bounds ha u lt hi
  unfold clipped;omega

theorem Represents.play (ha:Fits F a) (rep:Represents F a P H) (hi:i<a) :
    Represents F a (cut a F.c P (q*a+i)) (clipped F a q i H) := by
  intro p j hj
  unfold cut clipped
  rw [rep p j hj,removal ha hi hj]
  omega

theorem coords (ha:Fits F a) (x:Nat) : ∃ q i,i<a ∧ x=q*a+i := by
  refine ⟨x/a,x%a,Nat.mod_lt _ ha.pos,?_⟩
  rw [Nat.mul_comm];exact (Nat.div_add_mod x a).symm

private theorem play_on (ha:Fits F a) (rule : WordRule F a L)
    (ok:Good F a k H) (rep:Represents F a P H) (n:Nat) (top:∀ x,P x→x<n) :
    Loss a F.c off P ↔ L k H := by
  induction d:count P n using Nat.strongRecOn generalizing P k H with
  | ind _ ih =>
  have smaller {q i} (u:i<a) (p:P (q*a+i)) :
      Loss a F.c off (cut a F.c P (q*a+i)) ↔ L (min k q) (clipped F a q i H) := by
    obtain ⟨l,e,_⟩:=(rep _ _ u).mp p
    have dec:=size_down (Q:=cut a F.c P (q*a+i)) (fun _ t=>t.1) p
      (fun t=>t.2 (.inl rfl)) n (top _ p)
    exact ih _ (d ▸ dec) (ok.play ha l u e) (rep.play ha u) (fun _ t=>top _ t.1) rfl
  rw [recursion,rule _ _ ok,and_iff_right (show ¬off P from id)]
  apply not_congr
  constructor
  · rintro ⟨x,p,r⟩
    obtain ⟨q,i,u,rfl⟩:=coords ha x
    obtain ⟨l,e,v⟩:=(rep _ _ u).mp p
    have :=ok.2.2.1 _ u
    exact ⟨q,i,l,by omega,u,e,v,(smaller u p).mp r⟩
  rintro ⟨q,i,l,_,u,e,v,r⟩
  have p:=(rep q i u).mpr ⟨l,e,v⟩
  exact ⟨_,p,(smaller u p).mpr r⟩

theorem loss_iff (ha: Fits F a) (rule : WordRule F a L) (ok: Good F a k H)
    (rep: Represents F a P H) : Loss a F.c off P ↔ L k H := by
  apply play_on ha rule ok rep ((k+3)*a)
  intro x p
  obtain ⟨q,i,u,rfl⟩:=coords ha x
  have :=(rep _ _ u).mp p
  have :=ok.2.2.1 _ u
  exact row_lt (j:=0) u (show q<k+3 by omega)

#print axioms loss_iff
end
end Interval.Rotor
