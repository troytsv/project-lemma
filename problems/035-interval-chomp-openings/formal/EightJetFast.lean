import EightJetGate
namespace Interval.Eight.Jet
noncomputable section
set_option maxRecDepth 5000
set_option maxHeartbeats 2100000
variable {a j t x y z i n b r d : Nat} {P Q : Board}


theorem Position.small (ha : 31≤a) (p : Position a j P) (h : x<a+1) (v : P x)
    (win : Loss a 8 (trigger a) (cut a 8 P x)) : False := by
  have :=p.lo;have :=p.hi;have :=p.gap x v
  obtain ⟨r,w,e⟩:=p.ready
  unfold neat at e
  obtain ⟨i,l,q,at'⟩ : ∃ i,(i<15 ∨ i=25) ∧
      read a (cut a 8 P x)=(full r (digits P (a+5) 6)).remove i ∧
      (i<11 ∧ x=i ∨ 11≤i ∧ 11≤x) := by
    by_cases o : x<11 ∨ a-3≤x
    · obtain ⟨i,l,rfl⟩:=locate ha (by omega : x<a+11) o
      refine ⟨i,?_,by rw [basic ha l v,e],?_⟩
      · unfold seat at h;split at h <;>omega
      unfold seat;split <;>omega
    have eq := central (by omega : 11≤x) (by omega : x<a-12) v
    have t : core a P%2=1 := congrArg Seed.p e
    exact ⟨25,.inr rfl,by rw [eq,e,t];rfl,.inr (by omega)⟩
  have a0 :=shortcut w l (digits P (a+5) 6)
  dsimp only at a0
  rw [←q] at a0
  rcases a0 with fire|⟨m,live,known⟩
  · exact (recursion.mp win).1 fire
  have l0 : reply i<11 := by unfold reply;split <;> omega
  have step :=(present ha (by omega:reply i<25)).mp live
  have r0 :=basic ha (by omega:reply i<25) step
  rw [seat,ite_eq_left l0] at step r0
  let R:=duo a 8 P x (reply i)
  have b : Spots a R := by
    intro z u
    have b:=p.bound _ u.1.1
    have m1 : ¬D a 8 x z:=u.1.2
    have m2 : ¬D a 8 (reply i) z:=u.2
    refine ⟨?_,p.gap _ u.1.1⟩
    unfold D at m1 m2
    have :=p.missing
    have t : x≠j-1 := by intro c;exact this (c ▸ v)
    unfold reply at m2;split at m2 <;> omega
  exact (recursion.mp win).2 ⟨_,step,terminal ha strategy b (by rwa [r0])⟩
#print axioms Position.small


theorem Position.medium (ha : 31≤a) (p : Position a j P)
    (l : a+1≤x) (h : x<a+5) (v : P x) :
    ∃ y,cut a 8 P x y ∧ Position a j (duo a 8 P x y) := by
  have :=p.lo;have :=p.hi
  obtain ⟨r,w,e⟩:=p.ready
  unfold neat at e
  obtain ⟨i,lt,e0⟩:=locate ha (by omega : x<a+11) (.inr (by omega))
  have i0 : 15≤i ∧ i<19 := by unfold seat at e0;split at e0 <;>omega
  subst x
  have b:=(present ha lt).mpr v
  have c:=basic ha lt v
  rw [e] at b c
  obtain ⟨m,t,r0,e1⟩:=pairing w i0.1 i0.2 _ b
  rw [←c] at m e1
  have y0 : 15≤mate i ∧ mate i<19 := by unfold mate;split <;>omega
  have q:=(present ha (by omega:mate i<25)).mp m
  have eq:=basic ha (by omega:mate i<25) q
  rw [e1] at eq
  let R:=duo a 8 P (seat a i) (seat a (mate i))
  have yy : a+1≤seat a (mate i) ∧ seat a (mate i)<a+5 := by unfold seat;split <;>omega
  have same : ∀ z,a+5≤z → z<a-1+j → (R z ↔ P z) := fun _ _ _ =>
    ⟨fun a=>a.1.1,fun b=>⟨⟨b,by unfold D;omega⟩,by unfold D;omega⟩⟩
  refine ⟨_,q,p.lo,p.hi,fun _ q=>p.gap _ q.1.1,fun q=>p.missing q.1.1,
    fun _ q=>p.bound _ q.1.1,⟨t,r0,?_⟩,?_,.inl ?_⟩
  · have k : digits R (a+5) 6=digits P (a+5) 6 := digEq (fun _ b=>same _ (by omega) (by omega))
    change neat t a R
    unfold neat;rw [k];exact eq
  · exact (congrArg (fun n=> n%2) (popEq same)).trans p.even
  intro z q;have :=p.bound _ q.1.1
  have h0 : ¬D a 8 (seat a i) z:=q.1.2;unfold D at h0;omega

theorem Position.short (ha : 31≤a) (p : Position a 12 P)
    (l : a+5≤x) (h : x<a-1+12) (v : P x) (e : read a P=full 255 63) :
    ∃ y,cut a 8 P x y ∧ Loss a 8 (trigger a) (duo a 8 P x y) := by
  obtain ⟨i,lt,e0⟩:=locate ha (by omega : x<a+11) (.inr (by omega))
  have i0 : 19≤i := by unfold seat at e0;split at e0 <;>omega
  subst x
  have c:=basic ha lt v
  rw [e] at c
  obtain ⟨m,r0⟩:=twelve i0 lt
  rw [←c] at m r0
  have q:=(present ha (by decide:16<25)).mp m
  have eq:=basic ha (by decide:16<25) q
  refine ⟨_,q,terminal ha strategy ?_ (by unfold duo;rwa [eq])⟩
  intro z u
  have b:=p.bound _ u.1.1
  have d : ¬D a 8 (seat a 16) z:=u.2
  exact ⟨by unfold D seat at d;rw [ite_eq_right (by decide)] at d;omega,p.gap _ u.1.1⟩
#print axioms Position.medium
#print axioms Position.short

theorem double {l r : Nat} (b : r≤l+a) (lx : l≤x) (ux : x<r) (ly : l≤y) (uy : y<r)
    (p : P x) (q : P y) (d : y≠x) (e : pop P l r%2=0) : pop (duo a 8 P x y) l r%2=0 := by
  have b0 := popDrop (Q:=cut a 8 P x) lx ux p
    (by intro j b w;unfold cut;apply and_congr_right;intro;unfold D;omega)
  have b1 := popDrop (Q:=duo a 8 P x y) ly uy (show cut a 8 P x y from ⟨q,by unfold D;omega⟩)
    (by intro j b w;unfold duo;rw [cut];apply and_congr_right;intro;unfold D;omega)
  omega

theorem Position.upper (ha : 31≤a) (p : Position a j P) (v : P x)
    (l : 2*a-1+(j-7)≤x) (h : x<2*a-1+j) : ∃ y,cut a 8 P x y ∧ Position a j (duo a 8 P x y) := by
  have :=p.lo;have :=p.hi
  obtain ⟨s,t,u⟩ : top a j P := p.phase.resolve_left (fun b=>by have:=b _ v;omega)
  obtain ⟨y,b,w,q,d⟩:=popOther l h v u
  let R:=duo a 8 P x y
  have same (z) (a0 : z<a-1+j) : R z ↔ P z :=
    ⟨fun r=>r.1.1,fun c=>⟨⟨c,by unfold D;omega⟩,by unfold D;omega⟩⟩
  have eq : read a R=read a P := by
    unfold read core
    simp only [Seed.mk.injEq]
    refine ⟨digEq ?_,digEq ?_,digEq ?_,congrArg (fun t=>t%2) (popEq ?_)⟩
    all_goals intros;exact same _ (by omega)
  refine ⟨y,⟨q,by unfold D;omega⟩,p.lo,p.hi,fun _ q=>p.gap _ q.1.1,fun q=>p.missing q.1.1,
    fun _ q=>p.bound _ q.1.1,⟨255,by decide,?_⟩,?_,.inr ⟨eq.trans s,fun _ b w=>(same _ (by omega)).mpr (t _ b w),
      double (by omega) l h b w v q d u⟩⟩
  · change neat 255 a R
    have v : digits R (a+5) 6=63:=congrArg Seed.k (eq.trans s)
    unfold neat;rw [eq,v,s]
  exact (congrArg (fun n=>n%2) (popEq (P:=R) (Q:=P) (l:=a+5) (r:=a-1+j)
    (fun _ _ b=>same _ b))).trans p.even

theorem Position.lower (ha : 31≤a) (p : Position a j P) (v : P x)
    (l : a+5≤x) (h : x<a-1+j) (req : below a j P ∨ 13≤j) :
    ∃ y,cut a 8 P x y ∧ Position a j (duo a 8 P x y) := by
  have :=p.lo;have :=p.hi
  obtain ⟨y,b,w,q,d,guard⟩ : ∃ y,a+5≤y ∧ y<a-1+j ∧ P y ∧ y≠x ∧
      (below a j P ∨ 13≤j ∧ (x=a+5 ∨ y=a+5)) := by
    by_cases o : below a j P ∨ x=a+5
    · obtain ⟨y,b,w,q,d⟩:=popOther l h v p.even
      exact ⟨y,b,w,q,d,by rcases req with u|u;exact .inl u;exact o.imp_right (fun z=>⟨u,.inl z⟩)⟩
    have t := (p.phase.resolve_left (fun b=>o (.inl b))).2.1
    exact ⟨a+5,by omega,by omega,t _ (by omega) (by omega),fun e=>o (.inr e.symm),
      .inr ⟨req.resolve_left (fun b=>o (.inl b)),.inr rfl⟩⟩
  let R:=duo a 8 P x y
  have same (z) (a0 : z<a+5) : R z ↔ P z :=
    ⟨fun r=>r.1.1,fun c=>⟨⟨c,by unfold D;omega⟩,by unfold D;omega⟩⟩
  obtain ⟨r,clr,ne⟩:=p.ready
  refine ⟨y,⟨q,by unfold D;omega⟩,p.lo,p.hi,fun _ q=>p.gap _ q.1.1,fun q=>p.missing q.1.1,
    fun _ q=>p.bound _ q.1.1,⟨r,clr,?_⟩,double (by omega) l h b w v q d p.even,.inl ?_⟩
  · change neat r a R
    simp only [neat,read,full,Seed.mk.injEq] at ne ⊢
    refine ⟨?_,?_,True.intro,?_⟩
    · exact (digEq (P:=P) (Q:=R) (x:=0) (n:=11) (fun _ b=>same _ (by omega))).trans ne.1
    · exact (digEq (P:=P) (Q:=R) (x:=a-3) (n:=8) (fun _ b=>same _ (by omega))).trans ne.2.1
    rw [show core a R=core a P from popEq (fun _ _ r=>same _ (by omega))]
    exact ne.2.2.2
  intro z m
  rcases guard with b|e
  · exact b z m.1.1
  have u : ¬D a 8 x z:=m.1.2
  have u' : ¬D a 8 y z:=m.2
  have :=p.bound z m.1.1
  unfold D at u u';omega
#print axioms Position.upper
#print axioms Position.lower

end
end Interval.Eight.Jet

