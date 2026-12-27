import ArchSteps
namespace Layers
open Interval
noncomputable section
variable {a c r x y v w t j b i k n : Nat} {P Q : Board}

variable {m : Nat}

theorem zeroSame (a c i : Nat) (P : Board) (h : i≠0) :
    T a (cut a c P i) 0 ↔ T a P 0 ∧ i≠a := by
  unfold T cut D; exact and_congr_right fun _ => by omega

theorem Arch.floor (s : Arch a c r m P) (l : x<a) (p : P x)
    (e : ¬endRow a (cut a c P x)) : losesAfter a c P x := by
  have := s.pos
  have := s.rd
  have := s.size
  have := s.away
  have := s.length
  have := s.cm
  have := s.na
  have := s.nb
  have := s.nh
  have := bd l p c
  have cx : 0<x ∧ x<r := by
    apply Classical.byContradiction; intro t; apply e; intro j q
    have := s.limit j q.1
    have := cutFloor s.toCeiling l q; omega
  have f := s.sub (s.stay x) (fun _ t => t.1) ((zeroSame _ _ _ _ (by omega)).mpr ⟨s.firstB,by omega⟩)
  have aux : Split a c r (cap a P) :=
    ⟨s.fieldCap,fun _ i p _ j u q => s.gap _ i p.1 _ j u q.1⟩
  have st : low a r (cut a c P x)=low a r P ∨ high a r (cut a c P x)=high a r P := by
    have low0 (Q : Board) : low a r (cap a Q)=low a r Q := popEq (fun _ _ h => sec (by omega))
    have high0 (Q : Board) : high a r (cap a Q)=high a r Q := popEq (fun _ _ h => sec h)
    have bc : cut a c (cap a P) x=cap a (cut a c P x) := by
      funext z; apply propext
      exact ⟨fun t => ⟨⟨t.1.1,t.2⟩,t.1.2⟩,fun t => ⟨⟨t.1.1,t.2⟩,t.1.2⟩⟩
    have := stable aux l
    rwa [bc,low0,low0,high0,high0] at this
  by_cases ne : low a r (cut a c P x)%2≠high a r (cut a c P x)%2
  · refine f.zeroB (by omega) ne ?_
    intro evenB
    have t := s.one (fun w => e (noRoof w x c))
    have v : x≠1 := by
      intro w
      have o : low a r (cut a c P x)=1 := by
        refine popSingle (by omega) (by omega) f.firstB ?_
        intro i _ u g; have := (hitLow s.toRange l u).mp g; omega
      omega
    exact (hitLow s.toRange l (by omega)).mpr ⟨t,by omega⟩
  by_cases z : T a (cut a c P x) (a-1) ∧ high a r (cut a c P x)=1
  · by_cases q : top a (cut a c P x) 0
    · have d := s.two z.1.1 q.1
      have h : D a c x (a+(a-2)) := by
        apply Classical.byContradiction; intro n
        have := uniqueAt (by omega) (by omega) z.1 z.2 (i:=a-2)
          (by omega) (by omega) ⟨d,n⟩; omega
      have f0 := z.1.2
      rw [s.compare l (by omega)] at h f0
      have eq : x=m-1 := by omega
      have n : num a (cut a c P x)=num a P := by
        apply popEq; intro i _ u
        refine ⟨fun t => t.1,fun t => ⟨t,?_⟩⟩
        have := s.limit _ t
        have lo := (cDown s.toCeiling t (x:=i) (by omega)).1
        have := s.gap _ (by omega) lo _ (by omega) (by omega) d
        unfold D; omega
      exact f.last1 (by omega) (by omega) z.1 z.2 q (by rw [n,s.nc])
    exact f.last0 (by omega) z.1 z.2 e q
  exact f.farOdd (by omega) (by omega) (by omega) e z

theorem Arch.middle (s : Arch a c r m P) (l : i<a) (p : T a P i)
    (e : ¬endRow a (cut a c P (a+i))) : losesAfter a c P (a+i) := by
  have := s.nb
  have := s.na
  have := s.nh
  have := s.pos
  have := s.rd
  have := s.eq
  have : i≠0 := by intro q; apply e; intro j g; have := cutB s.toCeiling l g; omega
  have f := s.sub (s.stay (a+i)) (fun _ v => v.1)
    ((topMove l (by omega)).mpr ⟨s.firstB,by omega⟩)
  have := intact (a:=a) (P:=P) i c
  by_cases h : i<r
  · have := ld s.toRange h p
    exact f.farEven (by omega) (by omega) (by omega)
  have := hd s.toRange (by omega) l p
  have q := f.zero
  have b := bd (a:=a) (by omega) q c
  have d : low a r (duo a c P (a+i) 0)=0 := by
    apply pop0; intro j _ u t
    have := (hitLow s.toRange (x:=0) (by omega) u).mp t; omega
  have j : high a r (duo a c P (a+i) 0)=high a r (cut a c P (a+i)) := by
    unfold duo; apply popEq; intro t g l; rw [hitHigh s.toRange (x:=0) (by omega) (by omega) g l]
    exact and_iff_left (by omega)
  have w : endRow a (duo a c P (a+i) 0) :=
    fun j t => t.2 (.inr (.inr (by omega)))
  exact answer q ((f.dropB (f.stay _) (fun _ t => t.1) w).mpr
    (.inl ⟨by omega,by unfold duo at d; omega,by unfold duo at j; omega⟩))

theorem arch (s : Arch a c r m P) : Loss a c off P := by
  refine steps (F:=Arch a c r m) s (n:=2*a+r) (fun _ q => q.bound) ?_
  intro Q z x p ih
  by_cases u : x<2*a
  · by_cases h : endRow a (cut a c Q x)
    · exact stripLoss z.base p u h
    by_cases f : x<a
    · exact z.floor f p h
    obtain ⟨i,rfl⟩ : ∃ i, x=a+i := ⟨x-a,by omega⟩
    exact z.middle (by omega) p h
  obtain ⟨i,rfl⟩ : ∃ i, x=2*a+i := ⟨x-2*a,by omega⟩
  have p0 : top a Q i := p
  have := z.rd
  have := z.limit _ p0
  have := z.away
  have := z.size
  obtain ⟨j,_,k,q,d⟩ := popOther (by omega) (by omega) p0 z.nc
  have g : top a (cut a c Q (2*a+i)) j := ⟨q,by unfold D; omega⟩
  obtain ⟨e,l⟩ := keepAB a c i Q
  obtain ⟨v,b⟩ := keepAB a c j (cut a c Q (2*a+i))
  have eq (t) (h : t<a) : T a (duo a c Q (2*a+i) (2*a+j)) t ↔ T a Q t :=
    (b _ h).trans (l _ h)
  have f := z.sub ((z.stay (2*a+i)).stay (2*a+j)) (fun _ t => t.1.1)
    ((eq _ (by omega)).mpr z.firstB)
  have ll : low a r (duo a c Q (2*a+i) (2*a+j))=low a r Q := popEq (fun _ _ u => eq _ (by omega))
  have hh : high a r (duo a c Q (2*a+i) (2*a+j))=high a r Q := popEq (fun _ _ u => eq _ u)
  have := numCut z.toCeiling p0
  have := numCut (z.stay _).toCeiling g
  have := z.nc
  exact answer g (ih _ g ⟨f,by unfold duo; rw [v,e,z.na],by rw [ll,z.nb],by rw [hh,z.nh],
    by unfold duo; omega,fun t u => (eq _ (by omega)).mpr (z.two t.1.1 u.1.1)⟩)
#print axioms arch
end
end Layers
