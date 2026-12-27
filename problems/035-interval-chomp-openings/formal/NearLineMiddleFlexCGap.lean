import NearLineMiddleFlexCSpec
import NearLineMiddleSwitchForms
namespace NearPass.Index
open Interval NearRim Band Fold
noncomputable section
variable {a c x y i j l r z b t h m n w : Nat} {P Q R : Board}
set_option maxHeartbeats 1900000
namespace Flex

theorem firstMiss (l : 1≤n) : (∀ z,3*a<z → z<3*a+n → P z) ∨
    ∃ j,1≤j ∧ j<n ∧ (∀ z,3*a<z → z<3*a+j → P z) ∧ ¬P (3*a+j) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases d : 1≤n
    · rcases ih d with f | ⟨j,g⟩
      · by_cases q : P (3*a+n)
        · left;intro z h v
          by_cases e : z=3*a+n
          · exact e.symm ▸ q
          exact f _ h (by omega)
        exact .inr ⟨n,d,by omega,f,q⟩
      exact .inr ⟨j,g.1,by omega,g.2.2⟩
    exact .inl (by intro z h v;omega)

theorem onset (o : t%2=1) (v : 3≤t) (p : P (3*a+1))
    (al : pairs P (3*a+2) (3*a+(t-1))) :
    (∀ z,3*a<z → z<3*a+(t-1) → P z) ∨
    ∃ w,2≤w ∧ w+3≤t ∧ w%2=0 ∧ (∀ z,3*a<z → z<3*a+w → P z) ∧
      ¬P (3*a+w) ∧ ¬P (3*a+w+1) := by
  rcases firstMiss (P:=P) (a:=a) (by omega : 1≤t-1) with g | ⟨w,l,h,f,n⟩
  · exact .inl g
  have e : w≠1 := fun b=>n (b.symm ▸ p)
  have d : w%2=0 := by
    by_cases r : w%2=0
    · exact r
    have q := (al (3*a+w-1) (by omega) (by omega) (by omega)).mp (f _ (by omega) (by omega))
    rw [Nat.sub_add_cancel (by omega)] at q;exact False.elim (n q)
  exact .inr ⟨w,by omega,by omega,d,f,n,mt (al _ (by omega) (by omega) (by omega)).mpr n⟩

theorem onsetBad (s : Size a c) (l : 2≤w) (u : w+3<c-2) (d : w%2=0)
    (f : ∀ z,3*a<z → z<3*a+w → P z) (n : ¬P (3*a+w)) (b : ¬P (3*a+w+1))
    (h : pop P (3*a+1) (3*a+(c-2))%2=1) : Bad a c P := by
  have := s.even
  refine ⟨w-1,w+2,by omega,by omega,by omega,by omega,by omega,?_,.inr ⟨by omega,?_⟩⟩
  · rw [Gap.add _ (j:=3*a+(w-1)) (by omega) (by omega),
        popfull (fun z l r=>f z (by omega) (by omega))] at h
    omega
  intro z l u;constructor
  · intro p
    have : z≠3*a+w := fun e=>n (e ▸ p)
    have : z≠3*a+w+1 := fun e=>b (e ▸ p)
    omega
  intro e;exact f _ (by omega) (by omega)

theorem onsetWin (s : Size a c) (wl : Switch.WideLaw a c) (ox : Switch.OddExit a c)
    (f : Deck a c (a-4) P) (x : P (3*a-1)) (l : 2≤w) (u : w+3≤t) (h : t≤c-7)
    (d : w%2=0) (g : ∀ z,3*a<z → z<3*a+w → P z) (n : ¬P (3*a+w)) (b : ¬P (3*a+w+1)) :
    Quiet a c P (2*a+t) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  let Q := duo a c P (2*a+t) (a+(w+2))
  have row : ∀ z,a≤z → z<2*a → (Q z ↔ z≠a+(w+2)) := by
    intro z j p;unfold Q;rw [duoBefore (by omega) (by omega),and_iff_right (f.fullB _ j p)];omega
  have cols : ∀ z, 2*a≤z → z<3*a → (Q z ↔ z<2*a+(w+2) ∨
      2*a+k a c+(w+2)≤z ∧ z<3*a-4 ∨ z=3*a-1) := by
    intro z j v;unfold Q;rw [duoEq];unfold D
    constructor
    · rintro ⟨p,e⟩
      have : z≠3*a-3 := fun b=>f.blank (b ▸ p)
      have : z≠3*a-2 := fun b=>f.noneY (b ▸ p)
      have : z≠3*a-4 := by
        intro e;exact (f.fullC _ j (by omega)).mp p (by omega)
      omega
    intro r;refine ⟨?_,by omega⟩
    by_cases v : z=3*a-1
    · exact v.symm ▸ x
    exact (f.fullC _ j (by omega)).mpr (by omega)
  have high : ∀ z, 3*a≤z → (Q z ↔ 3*a<z ∧ z<3*a+w) := by
    intro z j;unfold Q;rw [duoEq];unfold D
    constructor
    · rintro ⟨p,e⟩
      have : z≠3*a := fun v=>f.origin (v ▸ p)
      have : z≠3*a+w := fun v=>n (v ▸ p)
      have : z≠3*a+w+1 := fun v=>b (v ▸ p)
      omega
    intro y;exact ⟨g _ y.1 y.2,by omega⟩
  have top : ∀ i,c-3≤i → i<a → Q (a+i) := fun i j v=>(row _ (by omega) (by omega)).mpr (by omega)
  have far : Anchor.far a c Q%2=0 := by
    unfold Anchor.far
    rw [Gap.add _ (j:=2*a+k a c+(w+2)) (by omega) (by omega),
      Gap.add _ (l:=2*a+k a c+(w+2)) (j:=3*a-4) (by omega) (by omega),
      Gap.add _ (l:=3*a-4) (j:=3*a-1) (by omega) (by omega)]
    rw [pop0 (by intro z l r;rw [cols _ (by omega) (by omega)];omega),
        popfull (by intro z l r;rw [cols _ (by omega) (by omega)];omega),
        pop0 (by intro z l r;rw [cols _ (by omega) (by omega)];omega),
        popfull (by intro z l r;rw [cols _ (by omega) (by omega)];omega)]
    omega
  have gap : ¬Q (a+(w+2)) := fun p=>(row _ (by omega) (by omega)).mp p rfl
  have m : Switch.Dual a c (w+2) (w+2) Q := by
    refine ⟨duoFrame f.toFrame (by omega) (by omega),by omega,by omega,by omega,by omega,by omega,
      .inl top,fun i j=>(row _ (by omega) (by omega)).mpr (by omega),?_,?_,far,?_,gap,gap,?_,
      ⟨(row _ (by omega) (by omega)).mpr (by omega),(row _ (by omega) (by omega)).mpr (by omega)⟩,
      ?_,⟨w-1,.inr ⟨rfl,.inr ⟨by omega,by omega⟩,(high _ (by omega)).mpr (by omega)⟩,?_,?_⟩,
      fun _ _ _ _=>top⟩
    · intro i j;rw [cols _ (by omega) (by omega)];omega
    · intro i j p y r v
      have := (cols _ (by omega) (by omega)).mp p
      rw [row _ (by omega) (by omega)] at v;omega
    · intro z p;by_cases e : z<3*a
      · omega
      have := (high _ (by omega)).mp p;omega
    · intro z j v e;rw [row _ (by omega) (by omega),row _ (by omega) (by omega)];omega
    · intro z j v e;rw [row _ (by omega) (by omega),row _ (by omega) (by omega)];omega
    · have init : Switch.Trace Q (3*a) (3*a+1) 1 := .skip .empty (by rw [high _ (by omega)];omega)
      apply Switch.Trace.weaken (m:=1) _ (by omega)
      apply init.extend (by omega) (by omega) (by omega) _ (by omega)
      intro z j v e;rw [high _ (by omega),high _ (by omega)];omega
    intro z j v;rw [high _ (by omega)];omega
  apply refute (y:=a+(w+2))
  exact ⟨survives (f.fullB _ (by omega) (by omega)) (by omega) (by omega),
    Switch.solved s wl ox (.inr (.inl ⟨_,_,m⟩))⟩
#print axioms onsetWin
#print axioms onsetBad
end Flex
end
end NearPass.Index
