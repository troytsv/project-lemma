import NearLineMiddleFringeFlexDim
namespace NearPass.Index
open Interval NearRim Hall Band Anchor Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q R : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500

open Anchor.Reserve Switch
namespace Flex
theorem boundedevenCMove (s : Size a c) (pl : ProtectedLaw a c) (f : Panel a c r P) (par : r%2=1)
    (l : 0<i) (d : i<r) (e : i%2=0) :
    ∃ x,a+(c-1)≤x∧x≤a+k a c+2∧goodAt a c off (cut a c P (2*a+i)) x := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.pos;have := f.top
  let b := a+2*(c-1)
  have be : b=a+2*(c-1):=rfl
  have q := f.high.high (z:=b) s (by omega) (by omega)
  have n : above a (duo a c P (2*a+i) b)+1=above a P :=
    popDrop (by omega) (by omega) q (fun z l v => by
      rw [duoBefore (by omega) (by omega)]; exact and_congr_right (fun _ => by omega))
  have := f.count s
  have top : ∀ z,duo a c P (2*a+i) b z → z<2*a+r := by
    intro z p
    have := f.roof z p.1.1;have g := p.2;unfold D at g
    by_cases w : z<2*a
    · omega
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 2*a≤z by omega)
    have := (f.lowC s _ (by omega)).mp p.1.1;omega
  refine ⟨b,by omega,by omega,survives q (by omega) (by omega),?_⟩
  change Loss a c off (duo a c P (2*a+i) b)
  refine pl.even (r:=i) (duoFrame f.toFrame (by omega) (by omega))
    (fun z p=>by have :=top _ p;omega) l (by omega) e
    (fun j u=>(duoSame (by omega) (by omega) (by omega) (by omega)).mpr ((f.lowC s _ (by omega)).mpr (by omega)))
    (fun p=>p.1.2 (.inl rfl)) ?_ (by omega)
    (fun _=>(duoSame (by omega) (by omega) (by omega) (by omega)).mpr (f.high.high s (by omega) (by omega))) ?_
  · have p := (f.lowC s i (by omega)).mpr d
    have o : pop (duo a c P (2*a+i) b) (2*a) (2*a+r)+1=pop P (2*a) (2*a+r) :=
      popDrop (by omega) (by omega) p (fun z l v=>by
        rw [duoBefore (by omega) (by omega)];exact and_congr_right (fun _=>by omega))
    rw [popfull (fun z d v=>(f.row _ d (by omega)).mpr v)] at o
    unfold T
    rw [Gap.add _ (j:=2*a+r) (by omega) (by omega),
      pop0 (l:=2*a+r) (by intro z j v p;have :=top _ p;omega)]
    omega
  obtain ⟨g,m⟩:=f.mate s par d e
  refine ⟨g,?_⟩
  intro j l v p o
  obtain ⟨t,u,w,d,b⟩:=m j l v p.1.1 o
  exact ⟨t,u,w,(duoSame (by omega) (by omega) (by omega) (by omega)).mpr d,fun k l v p=>b k l v p.1.1⟩
open NearPass.Anchor.Gap
theorem boundedoddCMove (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c) (hh : HallLaw a c)
    (sl : ShortLaw a c) (pl : ProtectedLaw a c) (tl : TwoRowsLaw a c) (ol : OriginLaw a c)
    (f : Panel a c r P) (par : r%2=1) (pos : 0<l) (u : l<r) (odd : l%2=1) :
    ∃ x,a+(c-1)≤x∧x≤a+k a c+2∧goodAt a c off (cut a c P (2*a+l)) x := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.pos;have := f.top
  obtain ⟨v,m⟩ : ∃ v, v=0 ∧ 1<l ∨ v=2 ∧ l=1 ∧ ¬P (2*a+k a c) ∧ ¬P (2*a+k a c+1) := by
    by_cases j : 1<l
    · exact ⟨0,.inl ⟨rfl,j⟩⟩
    exact ⟨2,.inr ⟨rfl,by omega,
      fun p=>by have := (f.row _ (by omega) (by omega)).mp p;omega,fun p=>by have := (f.row _ (by omega) (by omega)).mp p;omega⟩⟩
  have vb : v=0 ∨ v=2 := by rcases m with m|m; all_goals omega
  let Q := duo a c P (2*a+l) (a+k a c+v)
  have eq : ∀ z,z<2*a+k a c → z≠2*a+l → z≠a+k a c+v → (Q z ↔ P z) :=
    fun z b d g=>duoSame (by omega) (by omega) d g
  have row : ∀ z, z<a+(c-2) → (Q z ↔ P z) := fun z b=>eq _ (by omega) (by omega) (by omega)
  have q := f.high.high s (z:=a+k a c+v) (by omega) (by omega)
  have p := survives (a:=a) (c:=c) (x:=2*a+l) q (by omega) (by omega)
  have eb := f.count s
  have bp : U a P (c-2)%2=0 := by omega
  have e2 := (f.cnt s).1
  have cols : ∀ i,i<r → P (2*a+i) := fun i t=>(f.lowC s _ (by omega)).mpr t
  have eb : above a Q+1=above a P := by
    have b : above a (cut a c P (2*a+l))=above a P := cPop (by omega) (.inr (by omega))
    rw [← b];exact dPop (by omega) (by omega) (by omega) p
  have ec : T a Q (c-2)+1=T a P (c-2) := by
    unfold T Q duo;rw [cPop (by omega) (.inl (by omega))]
    exact dPop (by omega) (by omega) (by omega) (cols _ u)
  have n : Node a c l v Q := by
    refine ⟨duoFrame f.toFrame (by omega) (by omega),pos,odd,by omega,?_,
      fun i t=>(row _ (by omega)).mpr (f.prefixB _ (by omega)),?_,by omega,?_,
      fun i t=>(eq _ (by omega) (by omega) (by omega)).mpr (cols _ (by omega)),
      fun p=>p.1.2 (.inl rfl),by omega,?_,?_,?_⟩
    · rcases m with z|z
      · exact .inl z.1
      exact .inr ⟨z.1,z.2.1,(eq _ (by omega) (by omega) (by omega)).mpr (cols _ (by omega))⟩
    · unfold U;rw [popEq (Q:=P) (fun z _ t=>row z t)];exact bp
    · intro z b t
      exact ⟨fun w d=>w.2 (.inl d.symm),fun d=>(eq _ (by omega) (by omega) d).mpr
        (f.high.high s (by omega) t)⟩
    · intro d w;rcases m with m|m;all_goals omega
    · intro z b t h
      obtain ⟨i,rfl⟩:= Nat.exists_eq_add_of_le (show 2*a≤z by omega)
      rw [Nat.add_assoc,eq _ (by omega) (by omega) (by omega),eq _ (by omega) (by omega) (by omega),
        f.lowC s _ (by omega),f.lowC s _ (by omega)];omega
    intro z p
    have := f.roof _ p.1.1;have d := p.2;unfold D at d
    rcases m with m|⟨_,_,r,t⟩
    · omega
    have n : z≠2*a+k a c := fun e=>r (e ▸ p.1.1)
    have n' : z≠2*a+k a c+1 := fun e=>t (e ▸ p.1.1)
    omega

  refine ⟨a+k a c+v,by omega,by omega,p,?_⟩
  apply play s ll hl hh sl pl n
  · intro _ _ _ d w;rcases m with m|m; all_goals omega
  intro R j change'
  have gap : ∀ i,i<c-2 → (R (2*a+i) ↔ i<r ∧ i≠l) := by
    intro i b;rw [change'.row _ b]
    unfold Q;rw [duoBefore (by omega) (by omega),f.lowC s _ (by omega)];omega
  rcases m with ⟨rfl,t⟩|⟨rfl,rfl,t⟩
  · rcases f.ranks s par with u'|⟨w,g,bw,ow,ew⟩
    · apply j.terminal s ll hl hh
      have same : ∀ z,a+1≤z → z<a+(c-3) → (R z ↔ P z) := by
        intro z b t;obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (show a≤z by omega)
        exact (change'.low _ (by omega)).trans (row _ (by omega))
      exact u'.byEq (by omega) same
    apply lastAt s ll hl tl ol j gap u par (by omega) (w:=w) (by omega) (by omega) _ _ (.inr (by omega))
    · unfold U
      rw [popEq (Q:=P) (by
        intro z d h;obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le d
        exact (change'.low _ (by omega)).trans (row _ (by omega)))]
      exact ew
    unfold H;rw [popfull (fun z l v=>(j.high _ (by omega) v).mpr (by omega))];omega
  apply lastAt s ll hl tl ol j gap u par (by omega) (w:=2) (by omega) (by omega) _ _ (.inl rfl)
  · unfold U; rw [popfull (by
      intro z d h;obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le d; exact j.row _ (.inr (by omega)))];omega
  have t := j.cnt s;rw [ite_eq_left rfl] at t;omega
end Flex
end
end NearPass.Index
