import NearLineMiddleFringeFlexBalance
namespace NearPass.Index
open Interval NearRim Hall Band Anchor Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q R : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500

open Anchor.Reserve Switch
namespace Flex

theorem Arc.flame (s:Size a c) (f:Arc a c r u P) (o:r%2=1)
    (n:Next a r P w) (l:w≤c-3) (e:w%2=0) (d:t<c-3)
    (g:F a c (cut a c P (a+k a c+t))%2=1) :
    won a c (cut a c P (a+k a c+t)):=by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl;have :=f.pos;have :=f.top
  have h:3≤r:=by have :=f.test s _ n l;have :=f.stage.mode;omega
  obtain ⟨y,w',y',ev,b,m⟩:=f.second s n l o e
  have range:∀ z,2*a+k a c≤z → z<3*a → cut a c P (a+k a c+t) z →
      2*a+k a c+y≤z ∧ z<2*a+k a c+t:=by
    intro z d v p
    have p':=(f.far _ d v p.1).2.2 y (by omega) b
    have :=p.2;unfold D at this;omega
  have jt:y<t:=by
    obtain ⟨z,d,v,p,_⟩:=popMin (show pop (cut a c P (a+k a c+t)) (2*a+k a c) (3*a)≠0 from by
      unfold F at g;omega)
    have :=range _ d v p;omega
  let Q:=duo a c P (a+k a c+t) (2*a-1)
  have l':=n.1
  have eq:∀ z,z<a+k a c → (Q z ↔ P z):=fun z d=>duoSame (by omega) (by omega) (by omega) (by omega)
  have C:∀ z,2*a≤z → z<2*a+k a c → (Q z ↔ z<2*a+r):=by
    intro z b d
    rw [←f.row _ b d];exact duoSame (by omega) (by omega) (by omega) (by omega)
  have pen:=f.full (2*a-1) (by omega) (by omega)
  have tip:=f.full (a+k a c+t) (by omega) (by omega)
  have eb:above a Q+2=above a P:=duoCount tip pen (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) c
  have hi:H a c Q 2+2=H a c P 2:=duoCount tip pen (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) c
  rw [(f.stock s).count s (by omega)] at hi
  have :=f.count s
  apply Hall.done (survives pen (by omega) (by omega))
  apply fire s (lowLaw s) (Table.highRule s) (common s).hall (Table.prot s) (Table.double s)
    (Table.origin s) (P:=Q) (h:=r) (y:=y) (t:=t)
  refine ⟨duoFrame f.toFrame (by omega) (by omega),h,o,by omega,ev,jt,by omega,
    fun _ j=>(eq _ (by omega)).mpr (f.front _ j),fun p=>f.stage.gap f.top ((trimLo (by omega)).mpr p.1.1),
    ?_,⟨(eq _ (by omega)).mpr (m _ (by omega) (by omega)),(eq _ (by omega)).mpr (m _ (by omega) (by omega))⟩,
    fun p=>b p.1.1,runEq (f.right s y' b) (fun z _ h=>eq _ (by omega)),
    (eq _ (by omega)).mpr (f.full _ (by omega) (by omega)),(eq _ (by omega)).mpr (f.full _ (by omega) (by omega)),
    by omega,by omega,fun p=>p.2 (.inl rfl),(C _ (by omega) (by omega)).mpr (by omega),
    (C _ (by omega) (by omega)).mpr (by omega),?_,(C _ (by omega) (by omega)).mpr (by omega),
    fun z d v p=>by have :=(C _ (by omega) v).mp p;omega,?_,?_⟩
  · intro z d v j
    rw [eq _ (by omega),eq _ (by omega)]
    obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (show a≤z by omega)
    rw [Nat.add_assoc]
    by_cases a':i<w
    · exact iff_of_false (n.2.2 _ (by omega) a') (n.2.2 _ (by omega) (by omega))
    exact iff_of_true (m _ (by omega) (by omega)) (m _ (by omega) (by omega))
  · intro z d v j;rw [C _ (by omega) (by omega),C _ (by omega) (by omega)];omega
  · intro z d p
    have := f.roof _ p.1.1;have b:=p.2;unfold D at b
    exact range z d (by omega) p.1
  unfold F
  rw [popEq (Q:=cut a c P (a+k a c+t)) (fun z d v=>by
    refine ⟨And.left,fun p=>⟨p,?_⟩⟩
    have :=f.far _ d v p.1;unfold D;omega)]
  exact g

end Flex
end
end NearPass.Index
