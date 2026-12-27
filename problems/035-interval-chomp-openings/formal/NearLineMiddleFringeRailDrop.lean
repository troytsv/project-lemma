import NearLineMiddleFringeRail
namespace NearPass.Index
open Interval NearRim Hall Band Anchor Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q R : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500


theorem Rail.lower (s : Size a c) (u : Rail a c r P) (b:1≤t) (v:t<r)
    (d:y=a+(t+1) ∧ t+1<r ∨ y=3*a+(t-1) ∧ 2≤t)
    (par : y=a+(t+1) → t%2=r%2) (opp : y=3*a+(t-1) → t%2≠r%2) (q:P y) : Rail a c t (duo a c P (a+t) y) :=by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl;have :=u.pos;have :=u.top
  have h:=u.front (a+t) (by omega) (by omega)
  have n:=u.count;have w:=u.short
  refine ⟨duoFrame u.toFrame (by omega) (by omega),b,by omega,
    fun z f e=>(duoSame (by omega) (by omega) (by omega) (by omega)).mpr (u.front _ f (by omega)),
    (fun p=>p.1.2 (.inl rfl)),
    fun z f e=>(duoSame (by omega) (by omega) (by omega) (by omega)).mpr (u.tail _ f e),
    (fun p=>u.blank p.1.1),
    fun z f e=>(duoSame (by omega) (by omega) (by omega) (by omega)).mpr (u.high _ f e),
    ?_,?_,?_,(fun p=>u.d0 p.1.1),?_⟩
  · rcases d with ⟨rfl,g⟩|⟨rfl,g⟩
    · have :=par rfl
      have e:above a (duo a c P (a+t) (a+(t+1)))+2=above a P:=
        duoCount h q (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) c
      omega
    have :=opp rfl
    have e:above a (cut a c P (a+t))+1=above a P:=dPop (by omega) (by omega) (by omega) h
    unfold above at *;unfold duo;rw [cPop (by omega) (by omega)];omega
  · rcases d with ⟨rfl,g⟩|⟨rfl,g⟩
    · have :=par rfl
      have e:U a (duo a c P (a+t) (a+(t+1))) (c-2)+2=U a P (c-2):=
        duoCount h q (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) c
      omega
    have :=opp rfl
    have e:U a (cut a c P (a+t)) (c-2)+1=U a P (c-2):=dPop (by omega) (by omega) (by omega) h
    unfold U at *;unfold duo;rw [cPop (by omega) (by omega)];omega
  · intro z l g;rw [duoEq,u.row _ l g];unfold D;omega
  intro z p;have :=p.1.2;unfold D at this;omega

end
end NearPass.Index
