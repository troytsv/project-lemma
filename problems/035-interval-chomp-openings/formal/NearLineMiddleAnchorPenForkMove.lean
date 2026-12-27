import NearLineMiddleAnchorPenForkLast
namespace NearPass.Anchor.Pen
open Interval NearRim Band Hall Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q : Board}
set_option maxHeartbeats 1000000

structure Merged (a c : Nat) (P : Board) : Prop extends Frame a c P where
  even : above a P%2=0
  last : P (2*a-1)
  pen : ¬P (2*a-2)
  many : 3≤H a c P 2
  swing : ∃ i, 3≤i ∧ i≤c-2 ∧ H a c P i=1 ∧ U a P i%2=0

theorem Fork.merge (s : Size a c) (f : Fork a c l m y P)
    (u : a+2≤i) (v : i<2*a-1) (q : P i)
    (d : a+2≤j) (e : j≤a+4) (p : P j) (ne : i≠j) :
    Merged a c (duo a c P i j) ∧
      H a c (duo a c P i j) 2+1+(if k a c+2≤y then 1 else 0)+
        (if a+k a c+2≤i then 1 else 0)=c-3 := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have : c-2≤m ∧ m≤c-1 := by have := f.width; omega
  have := f.le; have := f.max; have := f.odd
  let Q := duo a c P i j
  have b := f.evenB s
  have n : above a Q +2=above a P :=
    duoCount q p ne (by omega) (by omega) (by omega) (by omega) (by omega) c
  have t : H a c Q 2+(if a+k a c+2≤i then 1 else 0)=H a c P 2 := by
    split
    · exact popDrop (by omega) (by omega) q (fun z l r =>
        (duoBefore (by omega) (by omega)).trans (and_congr_right (fun _ => and_iff_left (by omega))))
    unfold H; rw [Nat.add_zero,popEq (Q:=P) (fun z l r => duoSame (by omega) (by omega) (by omega) (by omega))]
  have o := f.count s
  have last : Q (2*a-1) :=
    (duoSame (by omega) (by omega) (by omega) (by omega)).mpr (f.last s)
  have pen : ¬Q (2*a-2) := fun p => ((f.cols _ (by omega) (by omega)).mp p.1.1).2.2 rfl
  refine ⟨⟨duoFrame f.toFrame (by omega) (by omega),?_,last,pen,?_,?_⟩,?_⟩
  · change above a Q%2=0; omega
  · change 3≤H a c Q 2
    split at o <;> split at t <;> omega
  · by_cases h : i=a+(c-3)
    · have r : U a Q (c-3)+1=U a P (c-3) :=
        popDrop (by omega) (by omega) p (fun z l r =>
          (duoBefore (by omega) (by omega)).trans (and_congr_right (fun _ => and_iff_right (by omega))))
      rw [f.prefixB s (by omega)] at r
      exact ⟨_,by omega,by omega,singleton s (by omega) last
        (fun z l r => by rw [show z=2*a-2 by omega]; exact pen),
        show U a Q (c-3)%2=0 by omega⟩
    exact Pen.swing s last (by omega) (by omega)
      (show Q (a+(c-3)) from (duoSame (by omega) (by omega) (by omega) (by omega)).mpr
        (f.yes (by omega) (by omega) (by omega) (by omega) (by omega)))
      (fun z l r => by rw [show z=2*a-2 by omega]; exact pen)
  change H a c Q 2+1+(if k a c+2≤y then 1 else 0)+(if a+k a c+2≤i then 1 else 0)=c-3
  omega

theorem Fork.long (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (hh : HallLaw a c) (f : Fork a c l m y P) (d : 1<l)
    (u : a+2≤i) (v : i<2*a-1) (p : P i) : won a c (cut a c P i) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have : c-2≤m ∧ m≤c-1 := by have := f.width; omega
  have := f.le; have := f.max; have := f.odd
  obtain ⟨j,n,g,e,r⟩ : ∃ j, a+2≤j ∧ j≤a+3 ∧ i≠j ∧ min i j=a+2 := by
    by_cases h : i=a+2
    · exact ⟨a+3,by omega,by omega,by omega,by omega⟩
    exact ⟨a+2,by omega,by omega,h,by omega⟩
  have q := f.yes (i:=j) (by omega) (by omega) (by omega) (by omega) (by omega)
  have k' := (f.merge s u v p n (by omega) q e).1
  obtain ⟨t,b,o,s',w⟩ := k'.swing
  apply done (survives q e.symm (by omega))
  apply anchor (x:=2) (r:=2) (t:=t) s ll hl hh
  refine ⟨⟨k'.toFrame,by omega,by omega,rfl,by omega,rfl,k'.even,?_,?_,?_⟩,
    by omega,by omega,o,k'.last,w,s',Nat.le_trans (by decide : 2≤3) k'.many⟩
  · intro t; have := (duoBefore (by omega) (by omega)).mp t; omega
  · intro z l v o
    exact iff_of_true ((duoSame (by omega) (by omega) (by omega) (by omega)).mpr
      (f.yes (by omega) (by omega) (by omega) (by omega) (by omega)))
      ((duoSame (by omega) (by omega) (by omega) (by omega)).mpr
      (f.yes (by omega) (by omega) (by omega) (by omega) (by omega)))
  intro z b
  change duo a c P i j z ↔ _
  rw [duoEq,f.row _ b]; unfold D; split <;> omega

end
end NearPass.Anchor.Pen
