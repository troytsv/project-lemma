import NearLineMiddlePassOriginWin
namespace NearPass.Origin
open Interval NearRim Hall
noncomputable section
variable {a c x y i j l r z b t h m : Nat} {P Q : Board}
set_option maxHeartbeats 1300000


theorem oddOrigin (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (f : AtZero a c P) (u : above a P%2=1) (w : F a c P%2=1)
    (v : MinB a (cut a c P a) b) (o : b%2=0) : Loss a c off P := by
  apply origin s ll hl
  refine ⟨f,u,.inr ⟨w,?_⟩⟩
  rintro ⟨i,x,j,l,m,o',_⟩
  have q := bCut s m (by omega)
  by_cases n : b<i
  · exact q.2 _ n v.1
  exact v.2 _ (by omega) q.1

theorem exitOrigin (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (f : Frame a c P) (z : P a) (g : P (a+1) → P (a+2))
    (y : ¬P (2*a-1)) (q : P (2*a)) (u : above a P%2=0) (l : m≤c-2)
    (r : ∀ z, P z → z<3*a) (w : ∀ z, P z → 2*a≤z → z<2*a+m ∨ 2*a+k a c+m≤z)
    (h : HallMate a m P) (e : pop P (2*a+1) (2*a+m)%2=0) : ¬Loss a c off P := by
  have := s.width;have := s.offset
  have d : c-1<k a c := by unfold k;omega
  have d' : 0<m := by have := w _ q (by omega);omega
  by_cases even : F a c P%2=0
  · apply done q
    apply band s ll hl l
    have cm : above a (cut a c P (2*a))=above a P := cPop (by omega) (by omega)
    have cn : T a (cut a c P (2*a)) a+1=T a P a := dPop (by omega) (by omega) (by omega) q
    have cnt : L a c P=1+pop P (2*a+1) (2*a+m) := by
      unfold L
      rw [Gap.add _ (j:=2*a+1) (by omega) (by omega),
        popSingle (l:=2*a) (r:=2*a+1) (by omega) (by omega) q (by intro z j t;omega),
        Gap.add _ (l:=2*a+1) (j:=2*a+m) (by omega) (by omega),
        pop0 (l:=2*a+m) (by intro i j t p;have := w i p (by omega);omega),Nat.add_zero]
    have := counts s P
    refine ⟨⟨⟨f.keep (by omega),fun _ p => r _ p.1,survives z (by omega) (by omega),
      fun p => p.2 (.inl rfl)⟩,by omega,by omega⟩,?_,fun _ p => w _ p.1⟩
    obtain ⟨fn,rule⟩ := h
    refine ⟨fn,?_⟩
    intro i j t p a'
    obtain ⟨b,b',v,v'⟩ := rule i j t p.1 a'
    exact ⟨b,b',survives v (by omega) (by omega),fun _ g e k => v' _ g e k.1⟩
  by_cases b : P (a+1)
  · have cm : above a (cut a c P (a+1))+1=above a P := dPop (by omega) (by omega) (by omega) b
    have cf : F a c (cut a c P (a+1))=F a c P := by
      apply popEq; intro i j v
      rw [bMove s (by omega) (by omega) (by omega) v]
      exact ⟨fun p => p.1,fun p => ⟨p,by have := w _ p (by omega);omega⟩⟩
    apply done b
    apply oddOrigin s ll hl _ (by omega) (by omega) (b:=2) _ rfl
    · refine ⟨f.keep (by omega),survives z (by omega) (by omega),fun p => y p.1,
        survives q (by omega) (by omega),fun _ p=>r _ p.1,?_⟩
      intro i p j
      have := ((bMove s (by omega) (by omega) (by omega) (r _ p.1)).mp p).2
      omega
    refine ⟨survives (survives (g b) (by omega) (by omega)) (by omega) (by omega),?_⟩
    intro i j p
    by_cases a' : i=0
    · exact p.2 (.inl (by omega))
    exact p.1.2 (.inl (by omega))
  apply evenOrigin s ll hl _ u
  refine ⟨f,z,y,q,r,?_⟩
  intro i p j
  by_cases t : i<2*a+k a c
  · exact False.elim (b (forced s f p (by omega) (r i p) (by omega) (by omega)))
  omega

end
end NearPass.Origin

namespace NearPass
open Interval NearRim Origin
theorem originLaw {a c : Nat} (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c) :
    OriginLaw a c :=
  ⟨fun f r g u w m e => farLoss s ll hl f r g u w (evenFree s ll hl f g m e),
    evenOrigin s ll hl,oddOrigin s ll hl,exitOrigin s ll hl⟩
#print axioms originLaw
end NearPass
