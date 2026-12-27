import FanPassOddReplies
namespace Rim.Fans
open Interval
noncomputable section
variable {a c i x y z u v : Nat} {P Q : Board}
theorem Side.big (s : Size a c) (h : Side a c v P) (g : Legal a c P)
    (q : P x) (l : 3≤x) (k : x<a-c) (u : mode a c P)
    (f : far a c 2 (cut a c P x)%2=0) : Win a c (cut a c P x) := by
  have := s.width;have := s.offset
  have n := grDrop q k
  rcases u with ⟨e,_⟩|⟨e,d,_⟩
  · exact takeT s (step g _) (survives h.t (by omega) (by omega)) (by omega)
      (fun _ p => h.shape _ p.1) (by omega)
      (by unfold low;rw [cPop (by omega) (by omega)];have := h.base s;unfold low at this;omega) f
  have y := survives (a:=a) (c:=c) (x:=x) h.o (by omega) (by omega)
  have keep {z} (p : P z) (w : z≠x) (k : z≤a) (v : z≠1) :
      duo a c P x 1 z := survives (survives p w (by omega)) v (by omega)
  refine Play.pick y (groundFar s (pair g _ _)
    (keep h.t (by omega) (by omega) (by omega)) (keep h.l (by omega) (by omega) (by omega))
    (by have := grDrop (a:=a) (c:=c) y (by omega);omega) ?_ ?_)
  · intro z p
    have ne : z≠2*a := fun v => d (v ▸ p.1.1)
    have := h.shape _ p.1.1;have := p.2;unfold D at this;unfold rim;omega
  unfold far
  rw [popAdd _ (j:=2*a+1-c+2) (by omega) (by omega),
    pop0 (r:=2*a+1-c+2) (by intro z _ _ u;have := h.shape _ u.1.1;omega),Nat.zero_add,
    popEq (Q:=cut a c P x) (by
      intro z _ _;exact ⟨fun p => p.1,fun p => ⟨p,by unfold D;omega⟩⟩)]
  exact f

def family (a c v : Nat) (P : Board) := Side a c v P ∧ mode a c P

theorem Side.small (s : Size a c) (h : Side a c v P) (g : Legal a c P)
    (q : P x) (l : 3≤x) (k : x<a-c) (u : mode a c P)
    (f : far a c 2 (cut a c P x)%2=1) :
    ∃ y, cut a c P x y ∧ family a c v (duo a c P x y) := by
  have := s.width;have := s.offset;have := h.maxPt.2.1
  have lt := h.maxPt.clear s f k
  have b := h.move s (.inl ⟨l,lt⟩) f
  have n := grDrop q k
  have a0 (p : P (2*a)) : cut a c P x (2*a) := ⟨p,by unfold D;omega⟩
  have a1 (p : P (2*a+1)) : cut a c P x (2*a+1) := ⟨p,by unfold D;omega⟩
  rcases u with ⟨e,d⟩|⟨e,d,w⟩
  · by_cases ex : P (2*a)
    · exact ⟨_,a0 ex,b.high s (by omega),.inr
        ⟨by unfold duo;rw [grSame (by omega)];omega,gone _ _ _ _,
          survives (a1 (d.mp ex)) (by omega) (by omega)⟩⟩
    exact b.reply s (step g _) (by omega) (fun p => ex p.1) (fun p => ex (d.mpr p.1))
  exact ⟨_,a1 w,b.high s (by omega),.inl ⟨by unfold duo;rw [grSame (by omega)];omega,
    iff_of_false (fun p => d p.1.1) (gone _ _ _ _)⟩⟩

theorem Side.cMove (s : Size a c) (h : Side a c v P) (g : Legal a c P) (q : P x)
    (l : 2*a≤x) (u : mode a c P) : ∃ y, cut a c P x y ∧ family a c v (duo a c P x y) := by
  have := s.width;have := s.offset; have := h.shape _ q
  have b := h.high s l
  rcases u with ⟨e,d⟩|⟨e,d,w⟩
  · obtain ⟨y,k,p,t⟩ : ∃ y, 2*a≤y ∧ cut a c P x y ∧
        (x=2*a ∧ y=2*a+1 ∨ x=2*a+1 ∧ y=2*a) := by
      rcases show x=2*a ∨ x=2*a+1 by omega with rfl|rfl
      · exact ⟨_,by omega,survives (d.mp q) (by omega) (by omega),.inl (by omega)⟩
      exact ⟨_,by omega,survives (d.mpr q) (by omega) (by omega),.inr (by omega)⟩
    refine ⟨_,p,b.high s k,.inl ⟨by unfold duo;rwa [grSame (by omega),grSame (by omega)],
      iff_of_false ?_ ?_⟩⟩
    all_goals rintro ⟨⟨_,l⟩,m⟩;unfold D at l m;omega
  have ne : x≠2*a := fun e => d (e ▸ q)
  exact b.reply s (step g _) (by rwa [grSame (by omega)]) (fun p => d p.1)
    (fun p => p.2 (.inl (by omega)))
#print axioms Side.small
end
end Rim.Fans
