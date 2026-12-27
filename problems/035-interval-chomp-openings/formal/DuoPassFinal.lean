import DuoPassFinalPairs
namespace Screen.DuoPass.Final
open Interval Current.Wide.Arch Current.Wide.Arch.CrestPass
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k m i j x y t s b r z u v : Nat} {P Q W : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 2400000
open Screen.Coast Layers

theorem loss (s : Bounds a c k m) (early : Early a c m) (high : High a c m)
    (h : Lane a c m P) : Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l;have :=s.e;have :=s.odd
  induction t : pop P (4*a+3) (4*a+m) using Nat.strongRecOn generalizing P with
  | ind n ih =>
  refine Interval.recursion.mpr ⟨id,?_⟩
  rintro ⟨x,p,r⟩
  have z:=h.top x p
  by_cases u:x≤4*a
  · exact h.clear s u early ⟨p,r⟩
  by_cases e:x=6*a-1
  · subst x;exact ((h.join s).flip (by unfold D;omega)).reject ⟨p,r⟩
  by_cases e:x=5*a+1
  · subst x;exact (h.b1 s).reject ⟨p,r⟩
  by_cases e:x=4*a+1
  · subst x;exact h.left s ⟨p,r⟩
  by_cases e:x=4*a+2
  · subst x;exact h.two p
  by_cases v:4*a+m≤x
  · exact high h x v (by omega) ⟨p,r⟩
  obtain ⟨y,l,b,q,d⟩:=popOther (by omega) (by omega) p h.e
  let R:=duo a c P x y
  have f:= (Narrow.upperPair (a:=a) (by omega) (by omega) (by omega) (by omega)
    p q (Ne.symm d) c).2.2 _ _ (by omega) (by omega) l b (by omega)
  have g : Lane a c m R := by
    refine ⟨⟨(h.f.toReady.keep s.toSize (by omega)).keep s.toSize (by omega),
      fun _ lb ub=>⟨⟨h.f.haveAt _ lb ub,by unfold D;omega⟩,by unfold D;omega⟩⟩,
      ⟨⟨h.x,by unfold D;omega⟩,by unfold D;omega⟩,fun p=>h.two p.1.1,
      fun _ L U=>⟨⟨h.full _ L U,by unfold D;omega⟩,by unfold D;omega⟩,
      ⟨⟨h.last,by unfold D;omega⟩,by unfold D;omega⟩,
      fun x p=>h.top x p.1.1,?_⟩
    have :=h.e;unfold R;omega
  exact (Interval.recursion.mp r).2 ⟨y,⟨q,by unfold D;omega⟩,
    ih (pop R (4*a+3) (4*a+m)) (by unfold R;omega) g rfl⟩

theorem last (s : Bounds a c k m) (early : Early a c m) (high : High a c m)
    (v : Screen.slot m i) (il : 4≤i) :
    Loss a c off (board a c i 2 0 2 (atPt (6*a-1)) nil) := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l;have :=s.e
  have :=v.2.1
  let R:=board a c i 2 0 2 (atPt (6*a-1)) nil
  have occ (z) (p : Physical.Board a c z) : R z ↔
      (z≤5*a+1 ∧ z≠4*a+i ∧ z≠4*a+2) ∨ z=6*a-1 := by
    unfold R board atPt nil;simp only [p,true_and,or_false];omega
  have top (z) (p : R z) : z≤5*a+1 ∨ z=6*a-1 := by
    unfold R board atPt nil at p;simp only [or_false] at p;omega
  have phys (z) (p:R z) : Physical.Board a c z := by
    by_cases b:2*a≤z
    · exact Opening.phys s b
    exact (p.resolve_right (by unfold nil atPt;simp only [or_false];omega)).2.1
  refine loss s early high (P:=R) ⟨frontRoom s.region (by omega) ⟨phys,?_,?_⟩,
    (occ _ (Opening.phys s (by omega))).mpr (by omega),?_,
    fun z l u=>(occ _ (Opening.phys s (by omega))).mpr (by omega),
    (occ _ (Opening.phys s (by omega))).mpr (by omega),top,?_⟩
  · intro z b p;exact (occ z p).mpr (by omega)
  · intro y p x q d
    have :=(occ y (phys y p)).mp p
    rw [occ x q];unfold D at d;omega
  · rw [occ _ (Opening.phys s (by omega))];omega
  have f:=popDrop (P:=fun _=>True) (Q:=R) (x:=4*a+i)
    (by omega : 4*a+3≤4*a+i) (by omega : 4*a+i<4*a+m) trivial
    (by intro z l u;rw [occ _ (Opening.phys s (by omega))];simp only [true_and];omega)
  rw [popfull (P:=fun _=>True) (by intros;trivial)] at f;omega
#print axioms loss
#print axioms last
end
end Screen.DuoPass.Final
