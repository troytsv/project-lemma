import NearLineMiddleFringeNickWarm
namespace NearPass.Index
open Interval NearRim Hall Band Anchor Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q R : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500


theorem spanUntil {f : Nat → Prop} {q r : Nat} (p : f q) (j:q≤r) (n:¬f r) :
    ∃ d,q<d ∧ d≤r ∧ ¬f d ∧ ∀ i,q≤i → i<d → f i :=by
  induction r using Nat.strongRecOn with
  | ind r ih =>
    by_cases h : ∃ i,q≤i ∧ i<r ∧ ¬f i
    · obtain ⟨i,a,b,c⟩:=h
      obtain ⟨d,e,g,v,o⟩:=ih i b a c
      exact ⟨d,e,by omega,v,o⟩
    have : q≠r:=fun e=>n (e ▸ p)
    exact ⟨r,by omega,by omega,n,fun i a b=>Classical.byContradiction (fun k=>h ⟨i,a,b,k⟩)⟩

theorem Nick.rise (s : Size a c) (lip : LipLaw a c) (u : Nick a c l P) {q : Nat}
    (b:c-2≤i) (_v:i≤a-2) (p:P (a+i)) (d:q=max 1 (i-(c-1))) (odd:q%2=1)
    (t:P (3*a+q)) : won a c (cut a c P (a+i)) :=by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl;have :=u.lo;have :=u.hi;have :=u.odd
  have :=u.bound _ t
  have ni:=((u.row _ (by omega) (by omega)).mp p).2
  obtain ⟨w,j,h,g,r⟩:=spanUntil (f:=fun z=>P (3*a+z)) t (r:=l-1) (by omega)
    (fun n=>by have :=u.bound _ n;omega)
  have ew : w%2=0:=by
    by_cases e:w%2=0
    · exact e
    have y:=u.gap (3*a+(w-1)) (by omega) (by omega) (by omega)
    exact False.elim (g (by rw [show 3*a+w=3*a+(w-1)+1 by omega];exact y.mp (r _ (by omega) (by omega))))
  let Q:=duo a c P (a+i) (a+(w+1))
  have y:=(u.row (a+(w+1)) (by omega) (by omega)).mpr (by omega)
  apply done (survives y (x:=a+i) (a:=a) (by omega) (by omega))
  refine lip (P:=Q) (i:=i) (q:=q) (h:=w+1) ⟨duoFrame u.toFrame (by omega) (by omega),
    by omega,by omega,by omega,b,by omega,d,odd,by omega,?_,?_,?_⟩
  · intro z k n;unfold Q;rw [duoBefore (by omega) (by omega),u.row _ k n];omega
  · intro z k n;unfold Q;rw [duoEq,u.left _ k n];unfold D;omega
  intro z k
  unfold Q;rw [duoEq];unfold D
  constructor
  · rintro ⟨o,f⟩
    have :=u.bound _ o
    have : z≠3*a+w:=fun e=>g (e ▸ o)
    have : z≠3*a:=fun e=>u.none (e ▸ o)
    omega
  intro m
  obtain ⟨z,rfl⟩:=Nat.exists_eq_add_of_le k
  exact ⟨r _ (by omega) (by omega),by omega⟩

theorem Nick.high (s : Size a c) (sw : Hinge.GuardedLaw a c) (lip : LipLaw a c)
    (u : Nick a c l P) (b:c-2≤i) (v:i≤a-2) (p:P (a+i)) :
    won a c (cut a c P (a+i)) :=by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl;have :=u.lo;have :=u.hi;have :=u.odd
  by_cases m:l-1≤i-(c-1)
  · exact u.dry s b v p (fun _ q _=>by have :=u.bound _ q;omega)
  by_cases g:(max 1 (i-(c-1)))%2=1 ∧ P (3*a+max 1 (i-(c-1)))
  · exact u.rise s lip b v p rfl g.1 g.2
  exact u.warm s sw b v p (by omega) (fun h q=>g ⟨h,q⟩)

end
end NearPass.Index
