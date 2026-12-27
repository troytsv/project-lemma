import MiddleAnchorShort
import MiddleAnchorExtSpec
namespace MiddlePass.Anchor.Spine
open Interval Rim Band
noncomputable section
variable {a c x y i j l r z p h b t u v m e : Nat} {P Q : Board}
set_option maxHeartbeats 1000000

theorem Stock.same (v : Stock a c P) (e : ∀ z, a+(c-3)≤z → z<2*a → (Q z ↔ P z)) :
    Stock a c Q := by
  rcases v with h|⟨i,j,b,g,k,h⟩
  · exact .inl (fun i l u => (e _ (by omega) (by omega)).mpr (h _ l u))
  exact .inr ⟨i,j,b,g,k,fun i l u => (e _ (by omega) (by omega)).trans (h _ l u)⟩

theorem Stock.edge (s : Size a c) (v : Stock a c P) : P (a+(c-3)) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  rcases v with h|⟨i,j,b,g,k,h⟩
  · exact h _ (by omega) (by omega)
  exact (h _ (by omega) (by omega)).mpr (by omega)

theorem Stock.high (s : Size a c) (v : Stock a c P) (l : a+2*(c-1)≤z) (u : z<2*a) :
    P z := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  rcases v with h|⟨i,j,b,g,k,h⟩
  · exact fullAt h (by omega) u
  obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le (show a≤z by omega)
  exact (h _ (by omega) (by omega)).mpr (by omega)

theorem Stock.spare (s : Size a c) (v : Stock a c P) :
    ∃ i, c-1≤i ∧ i<d a c-1 ∧ i<2*(c-1) ∧ P (a+i) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  unfold d
  rcases v with h|⟨i,j,b,g,k,h⟩
  · exact ⟨c-1,by omega,by omega,by omega,h _ (by omega) (by omega)⟩
  by_cases e : c-1=i
  · by_cases o : j=c
    · exact ⟨c+1,by omega,by omega,by omega,(h _ (by omega) (by omega)).mpr (by omega)⟩
    exact ⟨c,by omega,by omega,by omega,(h _ (by omega) (by omega)).mpr (by omega)⟩
  by_cases o : c-1=j
  · exact ⟨c,by omega,by omega,by omega,(h _ (by omega) (by omega)).mpr (by omega)⟩
  exact ⟨c-1,by omega,by omega,by omega,(h _ (by omega) (by omega)).mpr (by omega)⟩

theorem Stock.even (s : Size a c) (v : Stock a c P) :
    pop P (a+(c-3)) (2*a)%2=0 := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  rcases v with h|⟨i,j,b,g,k,h⟩
  · rw [popfull (fun z j u => fullAt h j u)]; omega
  have m : ∀ z, a+(c-3)≤z → z<2*a → (P z ↔ z≠a+i ∧ z≠a+j) := by
    intro z j u
    obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le (show a≤z by omega)
    rw [h _ (by omega) (by omega)]; omega
  have n := popDrop (x:=a+i) (Q:=P) (l:=a+(c-3)) (r:=2*a) (P:=fun z=>z≠a+j)
    (by omega) (by omega) (by omega)
    (fun z l u => (m _ l u).trans and_comm)
  have q := popDrop (x:=a+j) (Q:=fun z=>z≠a+j) (l:=a+(c-3)) (r:=2*a) (P:=fun _=>True)
    (by omega) (by omega) trivial (fun z _ _ => (and_iff_right trivial).symm)
  rw [popfull (fun _ _ _ => trivial)] at q; omega

theorem Stock.count (s : Size a c) (v : Stock a c P) (_d : i≤c-2) :
    H a c P i=c-1-i := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  unfold H
  rw [popfull (fun z j u => v.high s (by omega) u)]; omega

theorem Stock.noAttack (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (f : Frame a c P) (z : P a) (v : Stock a c P)
    (k' : U a P (c-2)%2=0 ∨ T a P (c-2)%2=0) : Hall.AFree a c P := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  apply Hall.classify s ll hl f _ (fun _ _ => noHigh z)
  rintro i l ⟨o,_,⟨_,_,_,m,w⟩|⟨_,v',n,_⟩⟩
  · exact m.2 0 (by omega) z
  have j := v.count (i:=i) s (by omega)
  have e : i=c-2 := by omega
  subst i; omega

end
end MiddlePass.Anchor.Spine
