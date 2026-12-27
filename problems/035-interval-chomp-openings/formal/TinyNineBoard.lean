import TinyNineBoardPlay
namespace Interval.Crank
open Rotor (Form Fits cap clipped Cropped cap_bounds cap_le cap_self row_lt row_mono)
noncomputable section
variable {F:Form} {a k b t i j p q r : Nat} {H : Nat → Nat} {P : Board}
variable {L : Nat → (Nat → Nat) → Prop}
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000

def Missing (a j:Nat) (P:Board) (p:Nat) :=
  live a p j ∧ ¬P (p*a+j-7)

private theorem least (B:Nat→Prop) (n:Nat) (p:B n) : ∃ v,B v ∧ ∀ w,B w → v≤w := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
  by_cases b:∃ w,w<n ∧ B w
  · obtain ⟨w,l,d⟩:=b;exact ih _ l d
  exact ⟨n,p,fun w t=>Nat.le_of_not_gt fun u=>b ⟨w,u,t⟩⟩

def Heights (a:Nat) (P:Board) (H:Nat→Nat) :=
  ∀ j,j<a → Missing a j P (H j) ∧ ∀ p,Missing a j P p → H j≤p

theorem missingTop (ha:Fits F a) (hc:F.c=9) (hi:i<a)
    (p:live a k i) (hj:j<a) :
    Missing a j (cut a F.c P (k*a+i-7)) (k+cap F a i j) := by
  have z:=descendant ha hc hi hj p (Nat.le_refl _)
  exact ⟨z,fun v=>v.2 ((removal ha hc p.1 z.1 hi hj).mpr (Nat.le_refl _))⟩

theorem heights (ha:Fits F a) (hc:F.c=9) (hi:i<a) (p:live a k i)
    (P:Board) : ∃ H, Heights a (cut a F.c P (k*a+i-7)) H := by
  have one (j) : ∃ v,j<a →
      Missing a j (cut a F.c P (k*a+i-7)) v ∧
      ∀ q,Missing a j (cut a F.c P (k*a+i-7)) q → v≤q := by
    by_cases hj:j<a
    case neg => exact ⟨0,fun h=>False.elim (hj h)⟩
    obtain ⟨v,d⟩:=least _ _ (missingTop (P:=P) ha hc hi p hj)
    exact ⟨v,fun _=>d⟩
  exact ⟨fun j=>Classical.choose (one j),fun j=>Classical.choose_spec (one j)⟩

theorem Heights.rep (ha:Fits F a) (hc:F.c=9) (f:Front a F.c (Physical.Board a F.c) t P)
    (h:Heights a P H) : Represents F a P H := by
  intro q j u
  obtain ⟨⟨z,v⟩,r⟩:=h j u
  refine ⟨fun w=>?_,?_⟩
  · have p:=(square_all ha hc u).mp (f.1 _ w)
    refine ⟨p,Nat.lt_of_not_ge (fun e=>v (f.2.2 _ w _ ((square_all ha hc u).mpr z) ?_))⟩
    exact (removal ha hc z.1 p.1 u u).mpr (by rw [cap_self];omega)
  rintro ⟨l,k⟩;apply Classical.byContradiction
  intro b;have :=r q ⟨l,b⟩;omega

theorem Heights.border (ha:Fits F a) (hc:F.c=9) (f:Front a F.c (Physical.Board a F.c) t P)
    (h:Heights a P H) (v:i<j) (u:j<a) :
    (j+F.c≤a+i → H j ≤ H i + 1) ∧ (i+F.c≤j → H i ≤ H j + 2) := by
  have li:i<a:=by omega
  obtain ⟨⟨wi,mi⟩,ri⟩:=h i li
  obtain ⟨⟨wj,mj⟩,rj⟩:=h j u
  constructor
  · intro d
    have b:= (Rotor.removal ha li u).mp ((Rotor.adjacent (p:=H i) ha v u).1 d)
    have s:=descendant ha hc li u wi b
    exact rj _ ⟨s,fun w=>mi (f.2.2 _ w _ ((square_all ha hc li).mpr wi)
      ((removal ha hc wi.1 s.1 li u).mpr b))⟩
  intro d
  have b:= (Rotor.removal ha u li).mp ((Rotor.adjacent (p:=H j) ha v u).2 d)
  have s:=descendant ha hc u li wj b
  exact ri _ ⟨s,fun w=>mj (f.2.2 _ w _ ((square_all ha hc u).mpr wj)
    ((removal ha hc wj.1 s.1 u li).mpr b))⟩

/-- Playing strictly below a silent cut produces a legal word in the shifted
    coordinates. Each height lies between the two bounds used by the scanner. -/
theorem front_word (ha:Fits F a) (hc:F.c=9)
    (f : Front a F.c (Physical.Board a F.c) (b*a+t-7) P)
    (kb : k≤b) (l : 1≤k) (u : k≤F.last) (hi:i<a)
    (early : k=F.last → i+F.delay≤a) (x : k*a+i-7<b*a+t-7) (p : P (k*a+i-7)) :
    ∃ H, Good F a k H ∧ Represents F a (cut a F.c P (k*a+i-7)) H ∧ Cropped F a k i b t H := by
  let T:=cut a F.c P (k*a+i-7)
  have closed:Front a F.c (Physical.Board a F.c) 0 T:=
    ⟨fun _ r=>f.1 _ r.1,fun _ v=>False.elim (by omega),
      fun _ r _ w d=>⟨f.2.2 _ r.1 _ w d,fun z=>r.2 (D.trans z d)⟩⟩
  have legal:=(square_all ha hc hi).mp (f.1 _ p)
  obtain ⟨H,h⟩:=heights ha hc hi legal P
  have c:=ha.1
  have :=Nat.mul_le_mul_right a l
  have lower (j) (hj:j<a) : k*a+i ≤ H j*a+j := by
    obtain ⟨z,w⟩:=(h j hj).1
    have :=Nat.mul_le_mul_right a z.1
    apply Nat.le_of_not_gt
    intro d
    exact w ⟨f.2.1 _ (by omega) ((square_all ha hc hj).mpr z),fun v=>by unfold D at v;omega⟩
  have top (j) (hj:j<a) : H j ≤ k+cap F a i j :=
    (h j hj).2 _ (missingTop ha hc hi legal hj)
  have base (j) (hj:j<a) : k≤H j ∧ (j<i → k<H j) := by
    have :=lower j hj
    have r:¬H j*a+j<k*a+i:=by omega
    rw [row_mono hj hi] at r;omega
  refine ⟨H,⟨l,u,?_,fun j hj=>(h j hj).1.1,⟨i,hi,?_,early⟩,
    fun _ _ w d=>h.border ha hc closed w d⟩,h.rep ha hc closed,?_⟩
  · intro j hj
    have :=base j hj;have :=top j hj;have :=cap_le (F:=F) (a:=a) (i:=i) (j:=j);omega
  · have :=base i hi;have e:=top i hi;rw [cap_self] at e;omega
  intro j hj
  have :=base j hj;have :=top j hj
  refine ⟨by omega,?_,by omega⟩
  apply Nat.le_of_not_gt
  intro d
  obtain ⟨z,w⟩:=(h j hj).1
  have below:H j*a+j<b*a+t:=by
    by_cases e:H j<b
    · exact row_lt hj e
    have eq:H j=b:=by split at d <;> omega
    rw [eq];split at d <;> omega
  exact w ⟨f.2.1 _ (by omega) ((square_all ha hc hj).mpr z),
    fun v=>by have :=(removal ha hc l z.1 hi hj).mp v;omega⟩

#print axioms front_word
end
end Interval.Crank
