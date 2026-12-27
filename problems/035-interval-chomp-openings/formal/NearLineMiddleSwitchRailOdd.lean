import NearLineMiddleSwitchRailEven
import NearLineMiddleAnchorGapThirdBase
namespace NearPass.Switch.Rails
open Interval NearRim Hall Band
noncomputable section
variable {a c i j t b l m r x y z d w v h q u b1 h1 : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

open Anchor hiding Packet Wing
open Anchor.Gap Anchor.Pen
theorem Rise.oddC (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c) (hh : HallLaw a c)
    (sl : ShortLaw a c) (pl : ProtectedLaw a c) (tl : TwoRowsLaw a c) (ol : OriginLaw a c) (f : Rise a c h y r P) (pos : 0<l) (u : l<r) (odd : l%2=1) :
    ¬goodAt a c off P (2*a+l) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have :=f.low;have :=f.odd;have :=f.span;have :=f.top;have :=f.oddB
  have :=f.pos;have :=f.before;have :=f.parity
  obtain ⟨v,m⟩ : ∃ v, v=0 ∧ 1<l ∨ v=2 ∧ l=1 ∧ ¬P (2*a+k a c) ∧ ¬P (2*a+k a c+1) := by
    by_cases j : 1<l
    · exact ⟨0,.inl ⟨rfl,j⟩⟩
    exact ⟨2,.inr ⟨rfl,by omega,
      fun p=>by have := f.highC _ (by omega) (by omega) p;omega,fun p=>by have := f.highC _ (by omega) (by omega) p;omega⟩⟩
  have vb : v=0 ∨ v=2 := by rcases m with m|m; all_goals omega
  let Q := duo a c P (2*a+l) (a+k a c+v)
  have eq : ∀ z,z<2*a+k a c → z≠2*a+l → z≠a+k a c+v → (Q z ↔ P z) :=
    fun z b d g=>duoSame (by omega) (by omega) d g
  have row : ∀ z, z<a+(c-2) → (Q z ↔ P z) := fun z b=>eq _ (by omega) (by omega) (by omega)
  have q := f.stock.high s (z:=a+k a c+v) (by omega) (by omega)
  have p := survives (a:=a) (c:=c) (x:=2*a+l) q (by omega) (by omega)
  obtain ⟨bp,e1,ew⟩:=f.counts s
  have e2 : T a P (c-2)=r := by
    unfold T;rw [Gap.add _ (j:=2*a+r) (by omega) (by omega),
      popfull (by intro z b u;obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le b;exact (f.lowC _ (by omega)).mpr (by omega)),
      pop0 (l:=2*a+r) (by
        intro z b u;obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (show 2*a≤z by omega)
        rw [f.lowC _ (by omega)];omega)]
    omega
  have cols : ∀ i,i<r → P (2*a+i) := fun i t=>(f.lowC _ (by omega)).mpr t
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
        (f.stock.high s (by omega) t)⟩
    · intro d w;rcases m with m|m;all_goals omega
    · intro z b t h
      obtain ⟨i,rfl⟩:= Nat.exists_eq_add_of_le (show 2*a≤z by omega)
      rw [Nat.add_assoc,eq _ (by omega) (by omega) (by omega),eq _ (by omega) (by omega) (by omega),
        f.lowC _ (by omega),f.lowC _ (by omega)];omega
    intro z p
    have := f.roof _ p.1.1;have d := p.2;unfold D at d
    rcases m with m|⟨_,_,r,t⟩
    · omega
    have n : z≠2*a+k a c := fun e=>r (e ▸ p.1.1)
    have n' : z≠2*a+k a c+1 := fun e=>t (e ▸ p.1.1)
    omega

  intro good;apply done p _ good.2
  apply play s ll hl hh sl pl n
  · intro _ _ _ d w;rcases m with m|m; all_goals omega
  intro R j change'
  have gap : ∀ i,i<c-2 → (R (2*a+i) ↔ i<r ∧ i≠l) := by
    intro i b;rw [change'.row _ b]
    unfold Q;rw [duoBefore (by omega) (by omega),f.lowC _ (by omega)];omega
  rcases m with ⟨rfl,t⟩|⟨rfl,rfl,t⟩
  · apply thirdLast s ll hl tl ol j gap u f.parity (by omega) (w:=y) (by omega) (by omega) _ _ (.inr (by omega))
    · unfold U
      rw [popEq (Q:=P) (by
        intro z d h;obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le d
        exact (change'.low _ (by omega)).trans (row _ (by omega)))]
      exact ew
    unfold H;rw [popfull (fun z l v=>(j.high _ (by omega) v).mpr (by omega))];omega
  apply thirdLast s ll hl tl ol j gap u f.parity (by omega) (w:=2) (by omega) (by omega) _ _ (.inl rfl)
  · unfold U; rw [popfull (by
      intro z d h;obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le d; exact j.row _ (.inr (by omega)))];omega
  have t := j.cnt s;rw [ite_eq_left rfl] at t;omega

#print axioms Rise.oddC

theorem Rise.answer (s : Size a c) (wl : ArchLaw a c) (f : Rise a c h y r P)
    (l : a≤z) (p : P z) : Hall.Answer a c (Family a c) (cut a c P z) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have :=f.low;have :=f.odd;have :=f.span;have :=f.top;have :=f.oddB
  have :=f.pos;have :=f.before;have :=f.parity

  by_cases b : z<a+(c-2)
  · obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le l
    exact f.lowB s (lowLaw s) p (by omega)
  by_cases d : z<2*a
  · obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le l
    exact .inl (f.highMove s wl (by omega) (by omega) p)
  by_cases w : z=2*a
  · subst z; exact .inl (f.cZero s (common s).hall)
  by_cases g : z<2*a+k a c
  · obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (show 2*a≤z by omega)
    have := (f.lowC _ (by omega)).mp p
    by_cases j : i%2=0
    · exact .inl (f.evenCMove s (Table.prot s) (by omega) (by omega) j)
    exact .inl (fun b=>Rise.oddC s (lowLaw s) (Table.highRule s) (common s).hall (Table.shortRule s)     (Table.prot s) (Table.double s) (Table.origin s) f (l:=i) (by omega) (by omega) (by omega) ⟨p,b⟩)
  exact f.outer s (by omega) p

#print axioms Rise.answer
end
end NearPass.Switch.Rails
