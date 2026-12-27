import NearLineMiddleFringeIsleMark
namespace NearPass.Index
open Interval NearRim Hall Band Anchor Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q R : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500

open Fold Switch

theorem H6.start (s:Size a c) (f:H6 a c i u t P) (fl:IsleFour a c) :
    Quiet a c P (3*a+u):=by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl;have :=f.pos;have :=f.oddU;have :=f.sep;obtain ⟨o,hi⟩:=f.inner
  let Q:=duo a c P (3*a+u) (3*a-2)
  have d:∀ z,3*a≤z → z<3*a+(c-2) → (Q z ↔ P z ∧ z≠3*a+u):=by
    intro z l v;unfold Q;rw [duoBefore (by omega) (by omega)];exact and_congr_right (fun _=>by omega)
  have b:pairs Q (3*a+1) (3*a+t):=by
    intro z l v e
    rw [d _ (by omega) (by omega),d _ (by omega) (by omega)]
    by_cases h:z<3*a+u
    · exact and_congr (f.before z l h e) (by omega)
    rw [f.tail _ (by omega) (by omega),f.tail _ (by omega) (by omega)];omega
  have gap:¬Q (3*a+t):=by rw [d _ (by omega) (by omega),f.tail _ (by omega) (by omega)];omega
  have tail:∀ z,3*a+t<z → z<3*a+(c-2) → Q z:=by
    intro z l v;rw [d _ (by omega) v,f.tail _ (by omega) v];omega
  apply refute (y:=3*a-2) ⟨survives f.y (by omega) (by omega),?_⟩
  refine fl (P:=Q) (i:=i) ?_ f.short ?_ ?_ ?_ ?_
  · exact ⟨((f.isleMark s (z:=3*a+u) (by omega) (by omega)).isleMark s (by omega) (by omega)),
      fun p=>f.blank p.1.1,fun p=>p.2 (.inl rfl),
      (duoSame (by omega) (by omega) (by omega) (by omega)).mpr f.x,by intro h;have :=f.short;omega⟩
  · have r:Trace Q (3*a) (3*a+t+1) 2:=
      ((shiftOnly (by omega) (by omega) (fun p=>f.gap p.1.1) b).skip gap).weaken (by omega)
    exact ⟨3*a+(c-2),by omega,Trace.weaken (r.extend (r:=3*a+(c-2)) (by omega) (by omega) (by omega)
      (fun z l v e=>iff_of_true (tail _ (by omega) (by omega)) (tail _ (by omega) (by omega)))
      (by omega)) (by omega)⟩
  · have p:P (3*a+u):=(f.tail _ (by omega) (by omega)).mpr (by omega)
    have m:weight a c Q+1=weight a c P:=popDrop (by omega) (by omega) p d
    have :=f.oddWeight s;omega
  · exact .inl (tail _ (by omega) (by omega))
  rintro ⟨q,v,j,e,g,l,o,_,m⟩
  by_cases n:q<t
  · have eq:=b (3*a+q) (by omega) (by omega) (by omega)
    rcases m with m|⟨_,m⟩
    all_goals rw [m _ (by omega) (by omega),m _ (by omega) (by omega)] at eq;omega
  have p:=tail (3*a+v-1) (by omega) (by omega)
  rcases m with m|⟨_,m⟩
  all_goals rw [m _ (by omega) (by omega)] at p;omega

end
end NearPass.Index
