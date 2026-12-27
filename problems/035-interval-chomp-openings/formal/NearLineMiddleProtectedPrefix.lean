import NearLineMiddleProtectedEven
namespace NearPass.Guarded
open Interval NearRim Band Hall
noncomputable section
variable {a c i j t b l m r x y z : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

theorem noOdd (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (f : Frame a c P) (h : ∀ z, P z → z<2*a) (m : EvenMate a c 0 P) :
    AFree a c P := by
  have := s.offset; have := s.width
  obtain ⟨_,v⟩ := linkOf m
  have ne : ∀ b, b<c-2 → MinB a P b → b%2=1 → False := by
    intro b l t o
    obtain ⟨_,i,_,q⟩ := v.path b ⟨by omega,l,t.1,o⟩
    exact t.2 _ i q
  apply classify s ll hl f
  · rintro x j ⟨_,_,⟨_,b,i,t,o⟩|⟨p,_⟩⟩
    · exact ne b (by omega) t o
    have := h _ p; omega
  intro x _ v; obtain ⟨b,i,t,o,_⟩ := v.minOdd; exact ne b i t o

theorem E.front (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c) (hh : HallLaw a c)
    (u : E a c r P) (l : i<r) (p : P (a+i)) : Answer a c (EvenState a c) (cut a c P (a+i)) := by
  have := s.width; have := s.offset; have := u.even; have := u.le; have := u.eb
  obtain ⟨j,t,b,n,e,k,m⟩ := adj l (by omega)
  have q := u.toCore.below s b
  obtain ⟨f,_,g,same,v⟩ := bPair s u.toCore p q (by omega) (by omega) n.symm
  have mate : EvenMate a c t (duo a c P (a+i) (a+j)) := by
    refine extendMate s u ?_ ?_ (by omega) (by omega)
    · intro y l r; rw [same _ (by omega)]; exact and_iff_left (by omega)
    intro y i j p odd
    rw [same _ (by omega)] at p
    rw [same _ (by omega)]
    exact ⟨u.toCore.below s (by omega),by omega⟩
  by_cases z : t=0
  · subst t
    have h : ∀ z, duo a c P (a+i) (a+j) z → z<2*a := by
      intro z p; by_cases e : z<2*a
      · exact e
      have := (v _ (by omega)).mp p; omega
    exact .inl (done (survives q (by omega) (by omega))
      ((hh.pure f h).mpr ⟨by omega,noOdd s ll hl f h mate⟩))
  obtain ⟨core,c'⟩ := bTrim s u.toCore p q (by omega) (by omega) n.symm (t:=t)
    (by omega) (by omega) (by omega) (by omega) (by intros; omega)
  exact returnB s q (by omega) (by omega) n.symm ⟨t,core,by omega,by omega,by omega,
    u.guard.down s same (fun _ p => p.1.1) (.inl ⟨by omega,by omega⟩),mate⟩

theorem extendB (s : Size a c) (u : E a c r P) (p : P (a+i)) (q : P (a+j))
    (l : i<a) (h : j<a) (n : i≠j) (m : r≤i) (b : r≤j)
    (guard : (i<c-2 ∧ j<c-2) ∨ i=a-1 ∨ j=a-1 ∨ ¬P (2*a-1))
    (exit : (∀ z, 2*a≤z → P z → z<2*a+i ∧ z<2*a+j) ∨
            (∀ z, 2*a+r≤z → P z → z≥2*a+i ∨ z≥2*a+j))
    (mate : ∀ Q, SameB a i j P Q → EvenMate a c r Q) :
    Answer a c (EvenState a c) (cut a c P (a+i)) := by
  have := s.width; have := s.offset; have := u.eb; have := u.ec; have := u.even
  obtain ⟨_,_,g,same,_⟩ := bPair s u.toCore p q l h n
  have w : Core a c r (duo a c P (a+i) (a+j)) ∧ T a (duo a c P (a+i) (a+j)) a%2=0 := by
    rcases exit with k|k
    · obtain ⟨f,v⟩ := bKeep s u.toCore p q l h n m b k
      exact ⟨f,by omega⟩
    obtain ⟨f,v⟩ := bTrim s u.toCore p q l h n u.pos (Nat.le_refl _) m b k
    exact ⟨f,by omega⟩
  refine returnB s q l h n ⟨r,w.1,u.even,w.2,by omega,
    u.guard.down s same (fun _ p => p.1.1) ?_,mate _ same⟩
  rcases guard with t|t|t|t
  · exact .inl t
  · exact .inr (fun p => p.1.2 (.inl (by omega)))
  · exact .inr (fun p => p.2 (.inl (by omega)))
  exact .inr (fun p => t p.1.1)

#print axioms E.front
#print axioms extendB
end
end NearPass.Guarded
