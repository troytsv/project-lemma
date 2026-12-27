import RotorBoardPlay
namespace Interval.Rotor
noncomputable section
variable {F:Form} {a k b t i j p q r : Nat} {H : Nat → Nat} {P : Board}
variable {L : Nat → (Nat → Nat) → Prop}
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000

theorem square (ha:Fits F a) (hj:j<a) :
    Physical.Board a F.c (q*a+j) ↔ 1≤q ∧ (q=1 → j+F.c≤a) := by
  have r:=ha.region
  unfold Physical.Board
  rw [←Physical.monoid r.2.1,member r]
  rcases (show q=0 ∨ q=1 ∨ 2≤q by omega) with rfl|rfl|l
  · rw [Nat.zero_mul];omega
  · rw [Nat.one_mul];omega
  have :=Nat.mul_le_mul_right a l
  have :=ha.pos;omega

def Missing (F:Form) (a j:Nat) (P:Board) (p:Nat) :=
  Physical.Board a F.c (p*a+j) ∧ ¬P (p*a+j)

private theorem least (B:Nat→Prop) (n:Nat) (p:B n) : ∃ v,B v ∧ ∀ w,B w → v≤w := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
  by_cases b:∃ w,w<n ∧ B w
  · obtain ⟨w,l,d⟩:=b;exact ih _ l d
  exact ⟨n,p,fun w t=>Nat.le_of_not_gt fun u=>b ⟨w,u,t⟩⟩

def Heights (F:Form) (a:Nat) (P:Board) (H:Nat→Nat) :=
  ∀ j,j<a → Missing F a j P (H j) ∧ ∀ p,Missing F a j P p → H j≤p

theorem heights (ha:Fits F a) (hi:i<a) (p:Physical.Board a F.c (k*a+i))
    (P:Board) : ∃ H, Heights F a (cut a F.c P (k*a+i)) H := by
  have one (j) : ∃ v, j<a →
      Missing F a j (cut a F.c P (k*a+i)) v ∧
      ∀ q,Missing F a j (cut a F.c P (k*a+i)) q → v≤q := by
    by_cases hj:j<a
    case neg => exact ⟨0,fun h=>False.elim (hj h)⟩
    have q:Missing F a j (cut a F.c P (k*a+i)) (k+cap F a i j):=by
      refine ⟨(square ha hj).mpr ?_,fun v=>v.2 ((removal ha hi hj).mpr (Nat.le_refl _))⟩
      have :=(square ha hi).mp p
      by_cases h:i=j
      · subst j;rw [cap_self];omega
      have :=cap_pos (F:=F) (a:=a) h;omega
    obtain ⟨v,d⟩:=least _ _ q
    exact ⟨v,fun _=>d⟩
  exact ⟨fun j=>Classical.choose (one j),fun j=>Classical.choose_spec (one j)⟩

theorem Heights.rep (ha:Fits F a) (f:Front a F.c (Physical.Board a F.c) t P)
    (h:Heights F a P H) : Represents F a P H := by
  intro q j u
  obtain ⟨⟨z,v⟩,r⟩:=h j u
  refine ⟨fun w=>?_,?_⟩
  · have p:=(square ha u).mp (f.1 _ w)
    refine ⟨p.1,p.2,Nat.lt_of_not_ge (fun e=>v (f.2.2 _ w _ z ?_))⟩
    exact (removal ha u u).mpr (by rw [cap_self];omega)
  rintro ⟨l,e,k⟩;apply Classical.byContradiction
  intro b;have :=r q ⟨(square ha u).mpr ⟨l,e⟩,b⟩;omega

theorem Heights.border (ha:Fits F a) (f:Front a F.c (Physical.Board a F.c) t P)
    (h:Heights F a P H) (v:i<j) (u:j<a) :
    (j+F.c≤a+i → H j ≤ H i + 1) ∧ (i+F.c≤j → H i ≤ H j + 2) := by
  have li:i<a:=by omega
  obtain ⟨⟨wi,mi⟩,ri⟩:=h i li
  obtain ⟨⟨wj,mj⟩,rj⟩:=h j u
  have :=(square ha li).mp wi;have :=(square ha u).mp wj
  exact ⟨fun d=>rj _ ⟨(square ha u).mpr (by omega),fun w=>mi (f.2.2 _ w _ wi
    ((adjacent ha v u).1 d))⟩,fun d=>ri _ ⟨(square ha li).mpr (by omega),fun w=>mj
    (f.2.2 _ w _ wj ((adjacent ha v u).2 d))⟩⟩

#print axioms heights
#print axioms Heights.rep
#print axioms Heights.border
end
end Interval.Rotor
