import NearLineMiddleFringeRailCore
namespace NearPass.Index
open Interval NearRim Hall Band Anchor Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q R : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500


theorem Still.restore (s : Size a c) (u : Still a c r P)
    (b:c-2≤j) (t:j≤a-2) (q:P (a+j)) (w:3*a≤z) (p:cut a c P (a+j) z) :
    Hall.Answer a c (RailForm a c) (cut a c P (a+j)) :=by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl;have :=u.pos;have :=u.top;have :=u.even
  have v:=u.roof _ p.1
  have y:j<2*(c-1):=by have :=p.2;unfold D at this;omega
  let x:=a+2*(c-1)
  have b0:x=a+2*(c-1):=rfl
  have l:=u.field.2.2 _ p.1 x (.inr (by omega)) (by unfold D;omega)
  let Q:=duo a c P (a+j) x
  have eb:above a Q+2=above a P:=duoCount q l (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) c
  have :=u.count
  have dry:∀ z,Q z → z<3*a:=by
    intro z q;have :=u.roof _ q.1.1;have :=q.2;unfold D at this;omega
  refine .inr ⟨x,survives l (by omega) (by omega),.inl ⟨r,?_⟩⟩
  change Still a c r Q
  refine ⟨⟨duoFrame u.toFrame (by omega) (by omega),u.pos,u.top,
    fun z f e=>(duoSame (by omega) (by omega) (by omega) (by omega)).mpr (u.front _ f e),
    (fun p=>u.gap p.1.1),
    fun z f e=>(duoSame (by omega) (by omega) (by omega) (by omega)).mpr (u.tail _ f e),
    (fun p=>u.blank p.1.1),
    fun z f e=>(duoSame (by omega) (by omega) (by omega) (by omega)).mpr (u.high _ f e),
    by omega,?_,?_,(fun p=>u.d0 p.1.1),fun z p=>by have :=dry _ p;omega⟩,u.even,
    u.aligned.byEq (by omega) (fun _ _ _=>duoSame (by omega) (by omega) (by omega) (by omega)),
    ?_,fun p=>u.edge p.1.1⟩
  · unfold U Q duo;rw [cPop (by omega) (by omega),cPop (by omega) (by omega)];exact u.short
  · intro z b t;unfold Q;rw [duoEq,u.row _ b t];unfold D;omega
  intro z b t e
  exact iff_of_false (fun p=>by have :=dry _ p;omega) (fun p=>by have :=dry _ p;omega)

theorem Still.attack (s : Size a c) (u : Still a c r P) (v:i<a) (p:P (a+i)) :
    Hall.Answer a c (RailForm a c) (cut a c P (a+i)) :=by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl;have :=u.pos;have :=u.top;have :=u.even
  by_cases b:i=0
  · subst i;exact .inl (nickFirst s u.toFrame (fun _ b _=>u.front _ b (by omega))
      (fun z j v=>u.high _ (by omega) v))
  by_cases t:i=1
  · subst i;exact .inl (u.one s)
  by_cases g:i=a-1
  · rw [show a+i=2*a-1 by omega];exact .inl (u.lastMove s)
  by_cases n:c-2≤i
  · by_cases l:∃ z,3*a≤z ∧ cut a c P (a+i) z
    · obtain ⟨z,d,w⟩:=l
      exact u.restore s n (by omega) p d w
    exact .inl (u.late s n (by omega) p (fun z p=>by
      by_cases d:3*a≤z
      · exact False.elim (l ⟨z,d,p⟩)
      omega))
  by_cases d:(min i r)%2=0
  · exact .inl (u.early s (by omega) (by omega) p d)
  by_cases w:P (3*a+(i-1))
  · exact .inr ⟨_,⟨w,by unfold D;omega⟩,.inr ⟨i,i,u.turn s (by omega) (by omega) (by omega) w⟩⟩
  exact again (u.front (a+(i-1)) (by omega) (by omega)) (u.front (a+(i-1)+1) (by omega) (by omega))
    (by omega) (by omega) (by omega) (.inr (by omega))
    (.inl ⟨_,u.trim s (by omega) (by omega) (by omega) w⟩)

end
end NearPass.Index
