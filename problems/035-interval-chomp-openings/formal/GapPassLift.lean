import GapPassNorth
import DuoPassYPairsDefs
import EdgeFifthPaired
import NorthYParity
namespace Screen.Coast.GapPass
open Interval Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k n m r i j t x y z : Nat} {P R : Board}
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

open DuoPass DuoPass.Y
def deck (a k : Nat) (P : Board) := ∀ z, P z → z≤4*a ∨ (4*a+k+3≤z ∧ z<5*a)
def same (a : Nat) (P R : Board) := ∀ z, z≤4*a → (R z ↔ P z)
def short (a : Nat) (P : Board) := fun z=> P z ∧ z≤4*a

theorem shorten (f : Room a c (3*a) P) : Room a c (3*a) (short a P) := by
  refine ⟨⟨⟨fun _ p=>f.ok.1 _ p.1,?_⟩,?_⟩,?_⟩
  · rintro y ⟨p,r⟩ x g u h
    exact ⟨f.ok.2 y p x g u h,by omega⟩
  · intro x l u;exact ⟨f.gen x l u,by omega⟩
  intro x l u;exact ⟨f.haveAt x l u,by omega⟩

theorem lifting (s : Bounds a c k n) (t : deck a k P) (f : Room a c (3*a) P)
    (q0 : P (3*a)) (loss : Loss a c off (short a P))
    (e : pop P (4*a+k+3) (5*a)%2=0)
    (north : ∀ {R}, Room a c (3*a) R → deck a k R → same a P R →
      ∀ j, 1≤j → j≤n → (∃ i, 3≤i ∧ i<j ∧ R (4*a+k+i)) → ¬goodAt a c off R (2*a+k+j))
    (clear : ∀ {R}, Room a c (3*a) R → deck a k R → same a P R →
      ∀ x, 3*a<x → x≤4*a → R x → (∃ i, 3≤i ∧ i≤n ∧ cut a c R x (4*a+k+i)) →
      ¬goodAt a c off R x) :
    Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  suffices ∀ R, Room a c (3*a) R → deck a k R → same a P R →
      pop R (4*a+k+3) (5*a)%2=0 → Loss a c off R from
    this P f t (fun _ _=>Iff.rfl) e
  intro R g h d o
  induction m : pop R (4*a+k+3) (5*a) using Nat.strongRecOn generalizing R with
  | ind v ih =>
    refine recursion.mpr ⟨id,?_⟩
    rintro ⟨x,p,b⟩
    by_cases u : 4*a<x
    · obtain ⟨l,r⟩:=(h _ p).resolve_left (by omega)
      obtain ⟨y,j,z,q,b'⟩:=popOther l r p o
      let T:=duo a c R x y
      have drop (w) (g : 4*a+k+3≤w) (e : w<5*a) :
          T w ↔ R w ∧ w≠x ∧ w≠y := by
        unfold T duo cut D
        constructor
        · rintro ⟨⟨p,l⟩,r⟩;exact ⟨p,by omega⟩
        rintro ⟨p,l,r⟩;exact ⟨⟨p,by omega⟩,by omega⟩
      have next : pop T (4*a+k+3) (5*a)+2=v := by
        have a₁:=popDrop (P:=R) (Q:=fun w=>R w ∧ w≠x) l r p (fun _ _ _=>Iff.rfl)
        have a₂:=popDrop (P:=fun w=>R w ∧ w≠x) (Q:=T) j z (x:=y) ⟨q,b'⟩
          (by intro w g e;rw [drop w g e,and_assoc])
        omega
      refine (recursion.mp b).2 ⟨y,⟨q,by unfold D;omega⟩,?_⟩
      refine ih (pop T (4*a+k+3) (5*a)) (by omega) T (CrestPass.kept s.toSize g (by omega) (by omega))
        (fun w p=>h w p.1.1) ?_ (by omega) rfl
      intro w v;exact ⟨fun p=>(d _ v).mp p.1.1,
        fun p=>⟨⟨(d _ v).mpr p,by unfold D;omega⟩,by unfold D;omega⟩⟩
    by_cases surv : ∃ i, 3≤i ∧ i≤n ∧ cut a c R x (4*a+k+i)
    case neg =>
      have eq : cut a c (short a P) x=cut a c R x := by
        funext z;apply propext
        refine ⟨fun q=>⟨(d _ q.1.2).mpr q.1.1,q.2⟩,fun q=>?_⟩
        rcases h z q.1 with l|⟨l,r⟩
        · exact ⟨⟨(d _ l).mp q.1,l⟩,q.2⟩
        obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 4*a+k≤z)
        exact False.elim (surv ⟨i,by omega,by omega,q⟩)
      exact (recursion.mp loss).2 ⟨x,⟨(d _ (by omega)).mp p,by omega⟩,by rwa [eq]⟩
    by_cases z : 3*a<x
    · exact clear g h d x z (by omega) p surv ⟨p,b⟩
    by_cases a' : x=3*a
    · subst x
      have r : Room a c (3*a+1) R := by
        refine ⟨g.toReady,?_⟩
        intro y l u
        by_cases v : y<3*a
        · exact g.haveAt _ l v
        rw [show y=3*a by omega]
        exact (d _ (by omega)).mpr q0
      exact (CoastPass.zero s.toSize s.e r (by omega)).reject ⟨p,b⟩
    obtain ⟨i,l,r,q⟩:=surv
    have del :=q.2
    unfold D at del
    obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 2*a+k≤x)
    exact north g h d j (by omega) (by omega) ⟨i,l,by omega,q.1⟩ ⟨p,b⟩

#print axioms lifting
end
end Screen.Coast.GapPass
