import EdgeEndsSecond
namespace EdgeEnds
open Interval Rim EdgePass
open Rim.EdgeFinish
noncomputable section
set_option maxHeartbeats 1000000
variable {a c x y t m : Nat} {P Q : Board} {I : Mark}

def extended (a c x : Nat) := 2*a+4-c≤x ∧ x<2*a+1
structure Wider (a c : Nat) (P : Board) : Prop where
  zone : ∀ x, P x → x<a+4-2*c ∨ middle a x ∨ extended a c x
  f : front P=5
  q : back a P=15
  n : N c P%2=1
  o : O a c P%2=0
  op : O a c P≠0
  e : pop P (2*a+4-c) (2*a+1)%2=0

theorem Wider.z (s : Size a c) (v : Wider a c P) : Z a c P=0 := by
  have := s.width; have := s.offset
  apply pop0; intro x l r p; have h := v.zone _ p
  unfold middle extended at h; omega

theorem Wider.leave (s : Size a c) (v : Wider a c P) (l : x≥c+1)
    (g : (low a c x ∧ O a c (cut a c P x)%2=1 ∧ back a (cut a c P x)=15) ∨
      (O a c (cut a c P x)%2=0 ∧ twoBit (back a (cut a c P x)))) (o : O a c (cut a c P x)≠0) :
    Return a c I (cut a c P x) := by
  have := s.width; have := s.offset
  obtain ⟨y,i,j,p⟩ := popPoint o
  have clear : ∀ z, duo a c P x y z → z<a+4-2*c ∨ middle a z := by
    intro z t
    have h := v.zone _ t.1.1; have e := t.2
    unfold extended at h; unfold D at e
    unfold middle at h ⊢; omega
  have f : front (duo a c P x y)=5 := by
    unfold duo; rw [frontEq s (by omega),frontEq s (by omega),v.f]
  have q : back a (duo a c P x y)=back a (cut a c P x) := backEq s (by omega) (by omega)
  have k : O a c (duo a c P x y)+1=O a c (cut a c P x) := dPop (by omega) i j p
  have e : W a c (duo a c P x y)=0 := by
    apply pop0; intro z i j t; have h := clear _ t; unfold middle at h; omega
  refine .inr ⟨_,p,.inr (terminal s (P:=duo a c P x y) ⟨⟨fun z t => (clear z t).imp_right Or.inl,
    .inr f,?_⟩,?_,?_,by rw [e],fun w => False.elim (w e)⟩)⟩
  · unfold duo N; rw [cPop (by omega) (by omega),cPop (by omega) (by omega)]; exact v.n
  · unfold twoBit at g; omega
  rcases g with ⟨_,_,a'⟩|⟨_,b⟩
  · exact .inl ⟨.inr (.inl (q.trans a')),by omega⟩
  exact .inr ⟨q.symm ▸ b,by omega⟩

theorem wider (s : Size a c) (v : Wider a c P) : Good a c P := by
  have := s.width; have := s.offset
  refine strategy (Wider a c) ?_ ⟨2*a+1,fun x p => by
    have h := v.zone x p; unfold middle extended at h; omega⟩ v
  intro Q b
  have f := terminalFlag (.inr b.f); have n := b.n; have q := b.q; have o := b.o; have op := b.op
  constructor
  · rintro (t|⟨_,_⟩)
    · rw [b.f,q] at t; exact t (by decide)
    omega
  intro x p
  rcases b.zone x p with r|⟨l,r⟩|⟨l,r⟩
  · by_cases e : x≤2
    · exact lowTip s e p (by omega)
    by_cases j : x<c+1
    · have z : Z a c (cut a c Q x)=0 := voidCut (b.z s)
      have i := nStep s (by omega) j p
      exact .inl (.inr ⟨by rw [sameFlag s (by omega)]; omega,by omega⟩)
    have k : O a c (cut a c Q x)+1=O a c Q := dPop (by omega) (by omega) r p
    exact b.leave s (by omega) (.inl ⟨⟨by omega,r⟩,by omega,(backEq s (by omega) (by omega)).trans q⟩)
      (by omega)
  · by_cases m : Five.small (front (cut a c Q x)) (back a (cut a c Q x))
    · rcases keyCheck s (.inr b.f) l r p (.inl (.inr (.inl q))) m with ⟨_,t⟩|⟨g,_⟩
      · have k := stayO (P:=Q) s l
        exact b.leave s (by omega) (.inr ⟨by omega,t⟩) (by omega)
      unfold twoBit at g; omega
    exact .inl (.inl m)
  obtain ⟨y,i,j,t,e⟩ := popOther l r p b.e
  have p' := survives (a:=a) (c:=c) (x:=x) t e (by omega)
  have v' := b.e
  have h1 : pop (cut a c Q x) (2*a+4-c) (2*a+1)+1=pop Q (2*a+4-c) (2*a+1) :=
    dPop (by omega) l r p
  have h2 : pop (cut a c (cut a c Q x) y) (2*a+4-c) (2*a+1)+1=
      pop (cut a c Q x) (2*a+4-c) (2*a+1) := dPop (by omega) i j p'
  have k : O a c (cut a c (cut a c Q x) y)=O a c Q := by
    rw [stayO s (by omega),stayO s (by omega)]
  refine .inr ⟨_,p',.inl ⟨fun z h => b.zone _ h.1.1,?_,?_,?_,by omega,by omega,by omega⟩⟩
  · rw [frontEq s (by omega),frontEq s (by omega),b.f]
  · rw [backEq s (by omega) (by omega),backEq s (by omega) (by omega),q]
  unfold N; rw [cPop (by omega) (by omega),cPop (by omega) (by omega)]; exact n

#print axioms wider
end
end EdgeEnds
