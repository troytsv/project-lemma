import NearLineMiddleFringeIsleFour
namespace NearPass.Index
open Interval NearRim Hall Band Anchor Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q R : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500

open Fold Switch

theorem H6.turn (s:Size a c) (f:H6 a c i u t P) (os:OpenSix a c)
    (l:u<y) (v:y<c-2) (d:P (3*a+y)) :
    ¬Loss a c off (cut a c P (3*a+y)) ∨
      ∃ z,cut a c P (3*a+y) z ∧ H6 a c i (y-1) t (duo a c P (3*a+y) z) ∧ 3*a≤z ∧ z<3*a+(c-2) :=by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl;have :=f.pos;have :=f.oddU;have :=f.sep;obtain ⟨o,hi⟩:=f.inner
  let M:=cut a c P (3*a+y)
  let Q:=duo a c P (3*a+y) (3*a+u)
  have y':=(f.tail _ (by omega) (by omega)).mp d
  have m:=f.dropD s (z:=3*a+y) (by omega) (by omega)
  have r:∀ z,3*a+(u+2)≤z → z<3*a+(c-2) → (M z ↔ z≠3*a+t ∧ z≠3*a+y):=by
    intro z l v
    unfold M cut;rw [f.tail _ (by omega) v];unfold D;omega
  by_cases b:Special c (min y t) (max y t)
  · exact .inl (badWin s m.toFlex (twinBad s (w:=u+2) (by omega) (by omega) (by omega) (by omega)
      (by omega) v (by omega) r b))
  have q:M (3*a+u):=survives ((f.tail _ (by omega) (by omega)).mpr (by omega)) (by omega) (by omega)
  have j:IsleSix a c i Q:=m.dropD s (by omega) (by omega)
  have tail:∀ z,3*a+(u+2)≤z → z<3*a+(c-2) → (Q z ↔ z≠3*a+t ∧ z≠3*a+y):=by
    intro z l v;rw [←r _ l v];exact ⟨And.left,fun p=>survives p (by omega) (by omega)⟩
  have p:pairs Q (3*a+1) (3*a+(u+2)):=by
    intro z l v e
    unfold Q;rw [duoBefore (by omega) (by omega),duoBefore (by omega) (by omega)]
    by_cases h:z<3*a+u
    · exact and_congr (f.before _ l h e) (by omega)
    rw [f.tail _ (by omega) (by omega),f.tail _ (by omega) (by omega)];omega
  rcases sixTwin s j (w:=u+2) (by omega) (by omega) (by omega) (by omega)
    f.inner v (by omega) (by omega) (fun p=>f.gap p.1.1) p tail b with h|h
  · exact .inr ⟨_,q,h,by omega,by omega⟩
  exact .inl (Hall.done q (os j h))

theorem H6.keep (s:Size a c) (f:H6 a c i u t P)
    (l:3*a+1≤z) (v:z+1<3*a+u) (e:z%2=(3*a+1)%2) :
    H6 a c i u t (duo a c P z (z+1)):=by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl;have :=f.pos;have :=f.oddU;have :=f.sep;obtain ⟨o,hi⟩:=f.inner
  refine ⟨(f.dropD s (by omega) (by omega)).dropD s (by omega) (by omega),
    fun p=>f.gap p.1.1,f.pos,f.oddU,f.sep,f.inner,?_,?_⟩
  · intro i b d m
    rw [duoBefore (by omega) (by omega),duoBefore (by omega) (by omega)]
    exact and_congr (f.before _ b d m) (by omega)
  intro z b d
  exact (duoSame (by omega) (by omega) (by omega) (by omega)).trans (f.tail _ b d)

end
end NearPass.Index
