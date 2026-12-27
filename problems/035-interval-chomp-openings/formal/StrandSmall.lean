import StrandFifteen
import StrandFrame

namespace Interval.Strand
variable {a c i x y : Nat} {C M T P : Board}

namespace Reply
theorem Frame.sealWith (w : Frame a c C M T) (s : Size a c) {Q : Board} (v : Loss a c (mark a) Q)
    (b : bounded P) (e : ∀ x, P x ↔ M x ∨ Q x)
    (f : ∀ x, Q x → C x) :
    Loss a c (mark a) P := by
  have p : Weave a c (mark a) P C T := by
    refine ⟨by have := s.bound;have := s.line;omega,?_,?_,fun Q _ => markOnly w.front Q,
       w.touch,w.keep,w.lands⟩
    · intro x q
      exact ((e x).mp q).symm.imp (f x) (w.cover x)
    intro t h
    exact iff_of_true ((e _).mpr (.inl (w.mates t h).1)) ((e _).mpr (.inl (w.mates t h).2))
  have o : only C P = Q := by
    funext j; apply propext
    exact ⟨fun ⟨q,g⟩ => ((e j).mp q).resolve_left (fun m => w.apart j m g),
      fun h => ⟨(e _).mpr (.inr h),f _ h⟩⟩
  rw [p.erase b,o]
  exact v


end Reply

set_option maxHeartbeats 4900000

def V15 : List Nat := [0,6,9,15,1028,1041,1047,2052,2065,2071,2127,3072,3078,3081,3087,7193,7199,8196,9216,9222,9231,10240,10246,10255,11287,11343,27735,31823]
theorem check15 : (V15.all (chart 15 Center.drops alert V15)) = true := by decide +kernel

theorem mask15_7199 (s : Size a c) (x : Nat) : pos 15 (Center.site a c) 7199 x ↔
    x=0 ∨ x=1 ∨ x=2 ∨ x=a-1 ∨ x=a ∨ x=c ∨ x=c-1 ∨ x=2*a-1 := by
  have := s.line;have := s.bound
  simp only [Reply.posNext,Reply.posEmpty,Center.site]
  simp +decide
  omega

theorem mask15_27735 (s : Size a c) (x : Nat) : pos 15 (Center.site a c) 27735 x ↔
    x=0 ∨ x=1 ∨ x=2 ∨ x=a ∨ x=a+2 ∨ x=c ∨ x=c-1 ∨ x=c-2 ∨ x=2*a-2 := by
  have := s.line;have := s.bound
  simp only [Reply.posNext,Reply.posEmpty,Center.site]
  simp +decide
  omega

theorem mask15_31823 (s : Size a c) (x : Nat) : pos 15 (Center.site a c) 31823 x ↔
    x=0 ∨ x=1 ∨ x=2 ∨ x=a-1 ∨ x=a+2 ∨ x=c ∨ x=c-1 ∨ x=2*a-1 ∨ x=c-2 ∨ x=2*a-2 := by
  have := s.line;have := s.bound
  simp only [Reply.posNext,Reply.posEmpty,Center.site]
  simp +decide
  omega

def V16 : List Nat := [0,6,9,15,27,29,1028,1041,1103,2052,2065,3072,3078,3081,7193,8196,8215,9216,9222,10240,10246,11268,11287,24607,27735]
theorem check16 : (V16.all (chart 16 Reply.drops alert V16)) = true := by decide +kernel

theorem mask16_7193 (s : Size a c) (x : Nat) : pos 16 (Reply.site a c) 7193 x ↔
    x=0 ∨ x=a-1 ∨ x=a ∨ x=c ∨ x=c-1 ∨ x=2*a-1 := by
  have := s.line;have := s.bound
  simp only [Reply.posNext,Reply.posEmpty,Reply.site]
  simp +decide
  omega

theorem mask16_1103 (s : Size a c) (x : Nat) : pos 16 (Reply.site a c) 1103 x ↔
    x=0 ∨ x=1 ∨ x=2 ∨ x=a-1 ∨ x=a+2 ∨ x=c := by
  have := s.line;have := s.bound
  simp only [Reply.posNext,Reply.posEmpty,Reply.site]
  simp +decide
  omega

theorem mask16_24607 (s : Size a c) (x : Nat) : pos 16 (Reply.site a c) 24607 x ↔
    x=0 ∨ x=1 ∨ x=2 ∨ x=a-1 ∨ x=a ∨ x=3 ∨ x=a+3 := by
  have := s.line;have := s.bound
  simp only [Reply.posNext,Reply.posEmpty,Reply.site]
  simp +decide
  omega

theorem mask16_27735 (s : Size a c) (x : Nat) : pos 16 (Reply.site a c) 27735 x ↔
    x=0 ∨ x=1 ∨ x=2 ∨ x=a ∨ x=a+2 ∨ x=c ∨ x=c-1 ∨ x=3 ∨ x=a+3 := by
  have := s.line;have := s.bound
  simp only [Reply.posNext,Reply.posEmpty,Reply.site]
  simp +decide
  omega

end Interval.Strand
