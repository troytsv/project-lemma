import NearLineMiddleAnchorGapWaveCut
namespace NearPass.Anchor.Gap
open Interval NearRim Band Hall Pen Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q : Board}
set_option maxHeartbeats 1000000

theorem Wave.clipNear (s : Size a c) (f : Wave a c r P)
    (v : ∀ z,2*a+3≤z → z<2*a+k a c → (Q z ↔ P z ∧ z<2*a+i))
    (e : pop Q (2*a+3) (2*a+k a c)%2=0) :
    pairs Q (2*a+3) (2*a+r) ∧ ¬Q (2*a+r) ∧ pairs Q (2*a+(r+1)) (2*a+k a c) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low;have := f.high;have := f.odd
  have g : ¬Q (2*a+r) := fun q=>f.gap ((v _ (by omega) (by omega)).mp q).1
  rw [Gap.add _ (j:=2*a+(r+1)) (by omega) (by omega),
    show 2*a+(r+1)=2*a+r+1 by omega,pop,ite_eq_left (show 2*a+3≤2*a+r by omega),bit0 g,
    Nat.add_zero,Nat.add_assoc] at e
  have l : pop Q (2*a+3) (2*a+r)%2=0 := by
    by_cases t : i≤r
    · rw [pop0 (l:=2*a+(r+1)) (fun z b u q=>by have := ((v _ (by omega) u).mp q).2;omega),
        Nat.add_zero] at e
      exact e
    rw [popEq (Q:=P) (fun z b u=>(v z b (by omega)).trans (and_iff_left (by omega)))]
    exact f.left.even (by omega)
  exact ⟨keepStart (x:=2*a+i) f.left (by omega) (fun z b w=>v _ b (by omega)) l,g,
    keepStart (x:=2*a+i) f.right (by omega) (fun z b w=>v _ (by omega) w) (by omega)⟩

theorem Wave.transfer (s : Size a c) (f : Wave a c r P)
    (v : ∀ z,2*a+3≤z → z<2*a+k a c → (Q z ↔ P z ∧ z<2*a+i))
    (e : pop Q (2*a+3) (2*a+k a c)%2=0)
    (g : ¬Q (2*a+k a c))
    (u : pairs Q (2*a+k a c+1) (3*a)) : Wave a c r Q := by
  obtain ⟨a,b,c⟩:=f.clipNear s v e
  exact ⟨f.low,f.high,f.odd,a,b,c,g,u⟩

theorem Wave.flank (s : Size a c) (f : Wave a c r P)
    (none : ∀ i,i<3 → ¬Q (2*a+i))
    (d : ∀ z,2*a+3≤z → z<2*a+k a c → (Q z ↔ P z ∧ z<2*a+i))
    (e : L a c Q%2=1) (x : i%2=0) :
    ∃ b, Two.First a c Q b ∧ b%2=1 := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low;have := f.high;have := f.odd
  unfold L at e
  rw [Gap.add _ (j:=2*a+3) (by omega) (by omega),
    pop0 (r:=2*a+3) (by intro z l u;obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le l;exact none _ (by omega)),Nat.zero_add] at e
  have m : i<r := by
    by_cases u : k a c≤i
    · rw [popEq (Q:=P) (fun z l v=>(d z l v).trans (and_iff_left (by omega)))] at e
      have := (f.rb s).even;omega
    by_cases n : r≤i
    · rw [Gap.add _ (j:=2*a+i) (by omega) (by omega),
        pop0 (l:=2*a+i) (fun z t v p=>by have := ((d _ (by omega) v).mp p).2;omega),
        popEq (Q:=P) (fun z l w=>(d z l (by omega)).trans (and_iff_left w)),Nat.add_zero,
        Gap.add _ (j:=2*a+(r+1)) (by omega) (by omega),← Nat.add_assoc,pop,
        ite_eq_left (show 2*a+3≤2*a+r by omega),bit0 f.gap] at e
      have a1:=f.left.even (by omega)
      have a2:=(f.right.sub (j:=2*a+i) (Nat.le_refl _) (by omega) rfl).even (by omega)
      rw [← Nat.add_assoc] at a2;omega
    omega
  obtain ⟨z,b,t,p,n⟩:=popMin (show pop Q (2*a+3) (2*a+k a c)≠0 by omega)
  obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le (show 2*a≤z by omega)
  refine ⟨j,⟨⟨by omega,p⟩,?_⟩,?_⟩
  · intro w q;by_cases v : w<3
    · exact False.elim (none _ v q.2)
    exact Nat.le_of_not_gt (fun z=>n _ (by omega) (by omega) q.2)
  obtain ⟨p,z⟩:=(d _ b t).mp p
  by_cases o : j%2=1
  · exact o
  have u := f.left (2*a+j-1) (by omega) (by omega) (by omega)
  rw [show 2*a+j-1+1=2*a+j by omega] at u
  exact False.elim (n _ (by omega) (by omega) ((d _ (by omega) (by omega)).mpr ⟨u.mpr p,by omega⟩))


structure Rest (a c r : Nat) (P : Board) extends Frame a c P where
  wave : Wave a c r P
  roof : ∀ z,P z → z<3*a
  absent : ¬P (2*a-1)
  baseB : ∀ i,i≤2 → P (a+i)
  eb : above a P%2=1
  high : H a c P 2%2=1
  origin : P (2*a)
  start : ∀ i,0<i → i≤2 → ¬P (2*a+i)

theorem Rest.near (s : Size a c) (f : Rest a c r P) : L a c P%2=1 := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  unfold L;rw [firstBit f.origin (by omega),Gap.add _ (j:=2*a+3) (by omega) (by omega),
    pop0 (r:=2*a+3) (by
      intro z l v;obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (show 2*a≤z by omega)
      exact f.start _ (by omega) (by omega))]
  have := (f.wave.rb s).even;omega

theorem Rest.pair (s : Size a c) (f : Rest a c r P) (p : P z) (t : 2*a<z) :
    Answer a c (Rest a c r) (cut a c P z) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.wave.low;have := f.wave.odd;have := f.wave.high;have := f.roof z p
  have h : 2*a+3≤z := by
    obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (show 2*a≤z by omega)
    exact Nat.le_of_not_gt (fun g=>f.start _ (by omega) (by omega) p)
  have n : z≠2*a+r := fun d=>f.wave.gap (d ▸ p)
  have n' : z≠2*a+k a c := fun d=>f.wave.zero (d ▸ p)
  obtain ⟨i,u,v,p,q,d,t⟩ : ∃ i, 2*a+3≤i ∧ i+1<3*a ∧ P i ∧ P (i+1) ∧
      (z=i ∨ z=i+1) ∧ ∀ Q : Board,
      (∀ z,2*a+3≤z → z<3*a → (Q z ↔ P z ∧ z≠i ∧ z≠i+1)) → Wave a c r Q := by
    by_cases l : z<2*a+r
    · obtain ⟨i,b,u,g,p,q,d⟩:=f.wave.left.mate p h l (by omega)
      refine ⟨i,b,by omega,p,q,d,?_⟩
      intro Q e
      exact ⟨f.wave.low,f.wave.high,f.wave.odd,
        f.wave.left.drop (by omega) (fun z l v=>e _ l (by omega)) g,
        fun p=>f.wave.gap ((e _ (by omega) (by omega)).mp p).1,
        f.wave.right.byEq (by omega) (fun z l v=>(e _ (by omega) (by omega)).trans
          (and_iff_left ⟨by omega,by omega⟩)),
        fun p=>f.wave.zero ((e _ (by omega) (by omega)).mp p).1,
        f.wave.far.byEq (by omega) (fun z l v=>(e _ (by omega) v).trans
          (and_iff_left ⟨by omega,by omega⟩))⟩
    by_cases l' : z<2*a+k a c
    · obtain ⟨i,b,u,g,p,q,d⟩:=f.wave.right.mate p (by omega) l' (by omega)
      refine ⟨i,by omega,by omega,p,q,d,?_⟩
      intro Q e
      exact ⟨f.wave.low,f.wave.high,f.wave.odd,
        f.wave.left.byEq (by omega) (fun z l v=>(e _ l (by omega)).trans
          (and_iff_left ⟨by omega,by omega⟩)),
        fun p=>f.wave.gap ((e _ (by omega) (by omega)).mp p).1,
        f.wave.right.drop (by omega) (fun z l v=>e _ (by omega) (by omega)) g,
        fun p=>f.wave.zero ((e _ (by omega) (by omega)).mp p).1,
        f.wave.far.byEq (by omega) (fun z l v=>(e _ (by omega) v).trans
          (and_iff_left ⟨by omega,by omega⟩))⟩
    obtain ⟨i,b,u,g,p,q,d⟩:=f.wave.far.mate p (by omega) (by omega) (by omega)
    refine ⟨i,by omega,u,p,q,d,?_⟩
    intro Q e
    exact ⟨f.wave.low,f.wave.high,f.wave.odd,
      f.wave.left.byEq (by omega) (fun z l v=>(e _ l (by omega)).trans
        (and_iff_left ⟨by omega,by omega⟩)),
      fun p=>f.wave.gap ((e _ (by omega) (by omega)).mp p).1,
      f.wave.right.byEq (by omega) (fun z l v=>(e _ (by omega) (by omega)).trans
        (and_iff_left ⟨by omega,by omega⟩)),
      fun p=>f.wave.zero ((e _ (by omega) (by omega)).mp p).1,
      f.wave.far.drop (by omega) (fun z l v=>e _ (by omega) v) g⟩
  have eq : ∀ z,z≤2*a → (duo a c P i (i+1) z ↔ P z) :=
    fun z h=>duoSame (by omega) (by omega) (by omega) (by omega)
  apply again p q (by omega) (by omega) (by omega) d
  refine ⟨duoFrame f.toFrame (by omega) (by omega),t _ (fun z b u=>duoBefore (by omega) (by omega)),
    fun _ p=>f.roof _ p.1.1,fun p=>f.absent p.1.1,fun i h=>(eq _ (by omega)).mpr (f.baseB i h),
    ?_,?_,(eq _ (by omega)).mpr f.origin,fun i d u p=>f.start i d u p.1.1⟩
  · unfold above;rw [popEq (Q:=P) (fun z l v=>eq _ (by omega))];exact f.eb
  unfold H;rw [popEq (Q:=P) (fun z l v=>eq _ (by omega))];exact f.high


theorem Rest.back (s : Size a c) (f : Rest a c r P) (p : P (a+i)) (d : 0<i) (u : i≤k a c)
    (n : T a P i%2=0) (e : F a c (cut a c P (a+i))%2=0) :
    Answer a c (Rest a c r) (cut a c P (a+i)) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.wave.low;have := f.wave.high;have := f.wave.odd
  have := f.eb;have := f.high
  have b : 3<i := by
    by_cases t : 3<i
    · exact t
    have m : T a P i=1 := popSingle (by omega) (by omega) f.origin (by
      intro z l v q;obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le l
      by_cases z : j=0
      · omega
      exact False.elim (f.start _ (by omega) (by omega) q))
    omega
  have nad : pop P (2*a+3) (2*a+i)%2=1 := by
    unfold T at n
    rw [firstBit f.origin (by omega),Gap.add _ (j:=2*a+3) (by omega) (by omega),
      pop0 (r:=2*a+3) (by
        intro z l v;obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le (show 2*a≤z by omega)
        exact f.start _ (by omega) (by omega))] at n;omega
  obtain ⟨_,_,pr,_⟩:=(f.wave.rb s) (2*a+i) (by omega) (by omega) nad
  rw [show 2*a+i-1=2*a+(i-1) by omega] at pr
  have q := Hall.forced (i:=i-1) s f.toFrame pr (by omega) (by omega) (by omega) (by omega)
  let Q := duo a c P (a+i) (a+(i-1))
  have near : ∀ z,2*a+3≤z → z<2*a+k a c → (Q z ↔ P z ∧ z<2*a+(i-1)) := by
    intro z l v;unfold Q;rw [duoEq];apply and_congr_right;intro _;unfold D;omega
  have right : pairs Q (2*a+k a c+1) (3*a) := by
    apply (f.wave.hit s d (by omega) e).byEq (by omega)
    intro z v w
    exact ⟨And.left,fun j=>⟨j,by have := j.2;unfold D at *;omega⟩⟩
  have eb : above a Q+2=above a P := duoCount p q (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) c
  have high : H a c Q 2=H a c P 2 :=
    popEq (fun z l v=>duoSame (by omega) (by omega) (by omega) (by omega))
  have ne : pop Q (2*a+3) (2*a+k a c)%2=0 := by
    rw [Gap.add _ (j:=2*a+(i-1)) (by omega) (by omega),
      pop0 (l:=2*a+(i-1)) (by intro z d t p;have := ((near _ (by omega) t).mp p).2;omega),
      popEq (Q:=P) (fun z l v=>(near _ l (by omega)).trans (and_iff_left v))]
    rw [show 2*a+i=2*a+(i-1)+1 by omega,pop,ite_eq_left (show 2*a+3≤2*a+(i-1) by omega),bit1 pr] at nad
    omega
  refine .inr ⟨_,survives q (by omega) (by omega),?_⟩
  change Rest a c r Q
  exact ⟨duoFrame f.toFrame (by omega) (by omega),
    f.wave.transfer s near ne (fun p=>f.wave.zero p.1.1) right,fun _ p=>f.roof _ p.1.1,
    fun p=>f.absent p.1.1,fun j v=>(duoSame (by omega) (by omega) (by omega) (by omega)).mpr
    (f.baseB _ v),by omega,by omega,(duoSame (by omega) (by omega) (by omega) (by omega)).mpr f.origin,
    fun i l v p=>f.start i l v p.1.1⟩

end
end NearPass.Anchor.Gap
