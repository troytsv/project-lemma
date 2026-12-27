import GapPassPairExit
namespace Screen.Coast.GapPass
open Interval Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k n m r i j t x y z : Nat} {P R : Board}
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

open CrestPass
variable {v : Bool} (s : Bounds a c k n) (b : Frame a c n P v)
include s b

theorem middle (l : 3≤x) (r : x<n) (px : P (3*a+x)) :
    ∃ y, P y ∧ ¬D a c (3*a+x) y ∧ Frame a c n (duo a c P (3*a+x) y) false ∧ (v=true → y=5*a+1) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  let R := cut a c P (3*a+x)
  have m : pop (row a R) 3 n +1=pop (row a P) 3 n := by
    refine popDrop l r px ?_
    intro z u v
    unfold row R cut
    exact and_congr_right fun _=>by unfold D;omega
  have hy : ∃ y, P y ∧ ¬D a c (3*a+x) y ∧
      (v=true ∧ y=5*a+1 ∨ v=false ∧ ∃ j, 3≤j ∧ j<n ∧ j≠x ∧ y=3*a+j) := by
    cases v with
    | true =>
      refine ⟨5*a+1,?_,by unfold D;omega,.inl ⟨rfl,rfl⟩⟩
      rw [show 5*a+1=4*a+(a+1) by omega]
      exact (b.top _).mpr (.inr (.inr ⟨rfl,rfl⟩))
    | false =>
      obtain ⟨j,p,q,g,h⟩:=popOther l r (show row a P x from px) b.even
      exact ⟨3*a+j,g,by unfold D;omega,.inr ⟨rfl,j,p,q,h,rfl⟩⟩
  obtain ⟨y,p,d,z⟩:=hy
  have t : 3*a+3≤y ∧ (y<3*a+n ∨ y=5*a+1) := by
    rcases z with ⟨_,rfl⟩|⟨_,j,l,r,_,rfl⟩ <;> omega
  refine ⟨y,p,d,?_,by rcases z with ⟨_,rfl⟩|⟨h,_⟩ <;> simp [*]⟩
  refine ⟨kept s.toSize b.f (by omega) (by omega),
    ⟨⟨b.q0,by unfold D;omega⟩,by unfold D;omega⟩,⟨⟨b.q1,by unfold D;omega⟩,by unfold D;omega⟩,
    fun t=>b.q2 t.1.1,fun t=>b.qn t.1.1,?_,by simp,?_,?_⟩
  · intro j l r
    exact ⟨⟨b.hi j l r,by unfold D;omega⟩,by unfold D;omega⟩
  · have e:=b.even
    change pop _ _ _ % 2=0
    rcases z with ⟨rfl,rfl⟩|⟨rfl,j,l',r',_,rfl⟩
    · rw [popEq (Q:=row a R) (by
        intro z l r
        exact and_iff_left (by unfold D;omega))]
      change _=1 at e;omega
    have dh:=popDrop (P:=row a R) (Q:=row a (duo a c P (3*a+x) (3*a+j))) l' r' ⟨p,d⟩ (by
      intro z u h;unfold row duo cut R
      exact and_congr_right fun _=>by unfold D;omega)
    change _=0 at e;omega
  intro j
  unfold duo cut D
  rw [b.top]
  rcases z with ⟨rfl,rfl⟩|⟨rfl,j,l,r,_,rfl⟩ <;> simp only [Bool.false_eq_true,and_false,
    or_false,and_true] <;> omega

theorem oneB (e : v=false) :
    Answer a c P (3*a+1) (5*a) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  subst v
  refine ⟨b.q1,⟨by rw [show 5*a=4*a+a by omega];exact (b.top _).mpr (by omega),by unfold D;omega⟩,?_⟩
  apply landPair s b .oneB
  all_goals first | rfl | omega | (intro i u h; unfold D; simp at h;omega) | (simp [Exit.full,Exit.head,Exit.last,Exit.holes] <;> omega)

theorem farX (e : v=false) (l : n<j) (r : j<a) :
    Answer a c P (3*a+j) (4*a+1) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  subst v
  refine ⟨b.hi j l r,⟨(b.top _).mpr (by omega),by unfold D;omega⟩,?_⟩
  apply landPair s b .farX
  all_goals first | rfl | omega | (intro i u h; unfold D; simp at h;omega) | (simp [Exit.full,Exit.head,Exit.last,Exit.holes] <;> omega)

theorem lowX (e : v=false) :
    Answer a c P (4*a) (4*a+1) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  subst v
  refine ⟨(b.top 0).mpr (by omega),⟨(b.top _).mpr (by omega),by unfold D;omega⟩,?_⟩
  apply landPair s b .lowX
  all_goals first | rfl | omega | (intro i u h; unfold D; simp at h;omega) | (simp [Exit.full,Exit.head,Exit.last,Exit.holes] <;> omega)

theorem farQ (e : v=true) (l : n<j) (r : j<a) :
    Answer a c P (3*a+j) (3*a+1) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  subst v
  refine ⟨b.hi j l r,⟨b.q1,by unfold D;omega⟩,?_⟩
  apply landPair s b .farQ
  all_goals first | rfl | omega | (intro i u h; unfold D; simp at h;omega) | (simp [Exit.full,Exit.head,Exit.last,Exit.holes] <;> omega)

theorem lowQ (e : v=true) :
    Answer a c P (4*a) (3*a+1) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  subst v
  refine ⟨(b.top 0).mpr (by omega),⟨b.q1,by unfold D;omega⟩,?_⟩
  apply landPair s b .lowQ
  all_goals first | rfl | omega | (intro i u h; unfold D; simp at h;omega) | (simp [Exit.full,Exit.head,Exit.last,Exit.holes] <;> omega)

theorem lowB (e : v=true) :
    Answer a c P (4*a+1) (5*a) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  subst v
  refine ⟨(b.top _).mpr (by omega),⟨by rw [show 5*a=4*a+a by omega];exact (b.top _).mpr (by omega),by unfold D;omega⟩,?_⟩
  apply landPair s b .lowB
  all_goals first | rfl | omega | (intro i u h; unfold D; simp at h;omega) | (simp [Exit.full,Exit.head,Exit.last,Exit.holes] <;> omega)
#print axioms middle
#print axioms farQ
end
end Screen.Coast.GapPass
