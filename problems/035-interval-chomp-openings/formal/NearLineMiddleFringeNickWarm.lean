import NearLineMiddleFringeNickDry
namespace NearPass.Index
open Interval NearRim Hall Band Anchor Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q R : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500


theorem Nick.warm (s : Size a c) (sw : Hinge.GuardedLaw a c) (u : Nick a c l P)
    (b:c-2≤i) (_v:i≤a-2) (_p:P (a+i)) (v0:i-(c-1)<l-1)
    (d: let q:=max 1 (i-(c-1)); q%2=1 → ¬P (3*a+q)) : won a c (cut a c P (a+i)) :=by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl;have :=u.lo;have :=u.hi;have :=u.odd
  have h : 2≤i-(c-1):=by
    by_cases t:2≤i-(c-1)
    · exact t
    have e:max 1 (i-(c-1))=1:=by omega
    exact False.elim (d (by rw [e]) (e.symm ▸ u.tip))
  dsimp only at d
  rw [show max 1 (i-(c-1))=i-(c-1) by omega] at d
  let Q:=duo a c P (a+i) (a+(c-4))
  have y:=(u.row (a+(c-4)) (by omega) (by omega)).mpr (by omega)
  have row (z) (b : a≤z) (t : z<2*a) : Q z ↔
      z≠a+(c-3) ∧ z≠a+(c-1) ∧ z≠a+i ∧ z≠a+(c-4) :=by
    unfold Q;rw [duoBefore (by omega) (by omega),u.row _ b t];omega
  have col (z) (b:2*a≤z) (e:z<3*a) : Q z ↔ z<2*a+(c-4) ∧ z≠2*a+l :=by
    unfold Q;rw [duoEq,u.left _ b e];unfold D;omega
  let w:=i+2-i%2
  have wi:i<w ∧ w≤2*(c-1) ∧ w%2=0:=by unfold w;omega
  have center (r) (d:i<r) (v:r≤2*(c-1)) (e:r%2=0) : pop Q (a+(c-2)) (a+r)%2=0:=by
    have :=Guarded.twoGaps (P:=Q) (x:=a+(c-1)) (y:=a+i) (l:=a+(c-2)) (r:=a+r)
      (by omega) (by omega) (by omega) (by intro z b d;rw [row _ (by omega) (by omega)];omega)
    omega
  have zrow (z) (b:3*a≤z) (v:z<3*a+(l-1)) :
      Q z ↔ P z ∧ 3*a+(i-(c-1))≤z :=by
    unfold Q;rw [duoEq];unfold D;apply and_congr_right;intro _;omega
  apply done (survives y (x:=a+i) (a:=a) (by omega) (by omega))
  refine sw (P:=Q) (r:=l) ⟨duoFrame u.toFrame (by omega) (by omega),by omega,u.odd,
    by omega,fun _ _=>(row _ (by omega) (by omega)).mpr (by omega),?_,
    fun _ _ _=>(row _ (by omega) (by omega)).mpr (by omega),
    center _ (by omega) (by omega) (by omega),
    fun _ _=>(col _ (by omega) (by omega)).mpr (by omega),?_,?_,?_,
    fun _ p=>u.bound _ p.1.1,.inl ?_⟩ ⟨w,(by omega),wi.2.1,wi.2.2,(center _ wi.1 wi.2.1 wi.2.2),?_,?_⟩
  · intro z b d g;rw [row _ (by omega) (by omega),row _ (by omega) (by omega)];omega
  · rw [col _ (by omega) (by omega)];omega
  · intro z b d g;rw [col _ (by omega) (by omega),col _ (by omega) (by omega)];omega
  · intro z j r o;rw [zrow _ j r,zrow _ (by omega) (by omega)]
    by_cases m:z=3*a
    · exact iff_of_false (by intro t;omega) (by intro t;omega)
    rw [u.gap z (by omega) r (by omega)]
    by_cases k:z+1=3*a+(i-(c-1))
    · exact iff_of_false (by intro t;omega) (by intro t;exact d (by omega) (k ▸ t.1))
    exact and_congr_right (fun _=>by omega)
  · intro z b d;rw [col _ (by omega) d];omega
  · intro z b d g;rw [row _ (by omega) (by omega),row _ (by omega) (by omega)];omega
  intro z j g
  have n:=(zrow _ j (u.bound _ g.1.1)).mp g
  unfold w
  by_cases r:z=3*a+(i-(c-1))
  · by_cases t:(i-(c-1))%2=1
    · exact False.elim (d t (r ▸ n.1))
    omega
  omega

end
end NearPass.Index
