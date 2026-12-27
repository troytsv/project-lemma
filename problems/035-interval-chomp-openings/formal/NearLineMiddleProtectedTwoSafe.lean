import NearLineMiddleProtectedTwoCuts
import NearLineMiddlePassFar
namespace NearPass.Two
open Interval NearRim Hall
noncomputable section
variable {a c i j t b l m r x y z v w d h : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

theorem changed (s : Size a c) (u : Valid a c P) : T a P a%2=0 := by
  rcases u with h|⟨_,p,q,_⟩
  · exact h.evenC
  rw [counts s];omega

theorem Clip.safe (s : Size a c) (u : Clip a c t P Q) (p : Valid a c P) : ¬Valid a c Q := by
  obtain ⟨d,h,g,m⟩ := u.counts' s
  have := u.b
  rintro (q|⟨o,l,r,_,b,f,e,_⟩)
  · have := q.evenB;have := q.evenC;rw [counts s] at this
    rcases p with v|⟨_,_,_,w,b,f,e,_⟩
    · have := v.evenB;omega
    have j := w t u.pos u.le
    have v : L a c Q%2=1 := by omega
    obtain ⟨i,y⟩ := leftMin (P:=Q) (a:=a) (c:=c) (by omega)
    have r := (u.first y).unique f
    exact (q.guard i y (by omega)).1 t u.pos u.le (by omega) (by omega)
  rcases p with v|⟨n,_⟩
  · exact (v.guard b (u.first f) e).1 t u.pos u.le (by omega) (by omega)
  omega

theorem Trim.safe (s : Size a c) (u : Trim a c t P Q) (p : Valid a c P) : ¬Valid a c Q := by
  have := u.b;have j := lEq u.left
  rintro (q|⟨o,l,r,_,b,f,e,x⟩)
  · have := q.evenB
    rcases p with v|⟨_,l,_,_,b,f,e,x⟩
    · have := v.evenB;omega
    have g := q.evenC;rw [counts s] at g
    obtain ⟨d,m⟩ := q.guard b (u.back f) e
    exact excl s (u.back f) d m (by omega) (by omega) (by
      intro i h;have := x i ((u.right i).mp h).1;omega)
  rcases p with v|⟨n,_⟩
  · obtain ⟨d,m⟩ := v.guard b (u.first f) e
    have g := v.evenC;rw [counts s] at g
    obtain ⟨i,h,_⟩ := rightMin s (P:=Q) (by omega)
    have := x i h;have := ((u.right i).mp h).2
    apply excl s (u.first f) d m (by omega) (by omega)
    intro y w;by_cases a : y<t
    · have := x y ((u.right y).mpr ⟨w,a⟩);omega
    omega
  omega

theorem baseSafe (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (f : Rows a c P) (p : Valid a c P) : ¬Loss a c off (cut a c P a) := by
  have := s.width;have := s.offset
  have b : above a (cut a c P a)+1=above a P := dPop (by omega) (by omega) (by omega) f.zero
  have f' := f.toFrame.keep (x:=a) (Nat.le_refl a)
  have g : Far a c (cut a c P a) := by
    intro z q l;have := ((bMove s (by omega) (by omega) l (f.bound _ q.1)).mp q).2;omega
  rcases p with v|⟨n,_,e,_⟩
  · exact farOdd s ll hl f' (by have := v.evenB;omega) (fun _ q=>f.bound _ q.1) g
  let Q := cut a c P a
  have j : F a c Q=F a c P := by
    apply popEq;intro z l h;unfold Q;rw [bMove s (by omega) (by omega) (by omega) h]
    exact and_iff_left (by omega)
  obtain ⟨z,l,h,q⟩ := popPoint (show F a c Q≠0 by omega)
  intro L
  have free : AFree a c Q := fun x _ w=>(recursion.mp L).2 ⟨x,w⟩
  have k : F a c (cut a c Q z)+1=F a c Q := dPop (by omega) l h q
  have v : above a (cut a c Q z)=above a Q := cPop (by omega) (by omega)
  exact done q (Origin.farLoss s ll hl (f'.keep (by omega : a≤z))
    (fun _ p=>f.bound _ p.1.1) (fun _ p=>g _ p.1) (by unfold Q at *;omega) (by omega)
    (Origin.farStep s ll hl f' g free l h q)) L

#print axioms baseSafe
#print axioms Trim.safe
#print axioms Clip.safe
end
end NearPass.Two
