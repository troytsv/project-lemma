import NearLineMiddleSwitchQSpec
namespace NearPass.Index
open Interval NearRim Hall Band
noncomputable section
variable {a c i j t b l m r x y z d w v h q : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

open Fold Switch


theorem Crest.notBad (s : Size a c) (f : Crest a c t P) : ¬Bad a c P := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.pos;have := f.oddT;have := f.lim
  rintro ⟨q,v,d,e,j,l,o,_,m|⟨u,m⟩⟩
  · by_cases b : q<t
    · have eq:=f.start (3*a+q) (by omega) (by omega) (by omega)
      rw [m _ (by omega) (by omega),m _ (by omega) (by omega)] at eq;omega
    have := (m _ (by omega) (by omega)).mp (f.suffix (3*a+v-1) (by omega) (by omega))
    omega
  by_cases b : q<t
  · have eq:=f.start (3*a+q) (by omega) (by omega) (by omega)
    rw [m _ (by omega) (by omega),m _ (by omega) (by omega)] at eq;omega
  have := (m _ (by omega) (by omega)).mp (f.suffix (3*a+v-1) (by omega) (by omega))
  omega

theorem Crest.paired (s : Size a c) (f : Crest a c t P) :
    Trace P (3*a) (3*a+(t+1)) 2 := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.pos;have := f.oddT;have := f.lim
  have b : Trace P (3*a) (3*a+1) 1 := Trace.empty.skip f.zero
  have d:= b.extend (by omega) (by omega) (by omega) f.start (by omega)
  exact (d.skip f.gap).weaken (by omega)

theorem Crest.run (s : Size a c) (f : Crest a c t P) : Run3 a c P := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.pos;have := f.oddT;have := f.lim
  apply Trace.weaken (m:=2) _ (by omega)
  apply (f.paired s).extend (by omega) (by omega) (by omega) _ (by omega)
  intro z l v d
  exact iff_of_true (f.suffix _ (by omega) (by omega)) (f.suffix _ (by omega) (by omega))

theorem Crest.trace (s : Size a c) (f : Crest a c t P)
    (l : t<x) (v : x<c-2) (e : x%2=0 ∨ x=c-3)
    (row : ∀ z,3*a≤z → z<3*a+(c-2) → (Q z ↔ P z ∧ z≠3*a+x)) :
    End3 a c Q := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.pos;have := f.oddT;have := f.lim
  have b : Trace Q (3*a) (3*a+(t+1)) 2 :=
    (f.paired s).byEq (by intro z l v;rw [row _ l (by omega),and_iff_left (by omega)])
  have first : ∀ i,t<i → i≤x → i%2=0 → Trace Q (3*a) (3*a+i) 2 := by
    intro i u v d
    apply b.extend (by omega) (by omega) (by omega) _ (by omega)
    intro z l v o
    rw [row _ (by omega) (by omega),row _ (by omega) (by omega),
      and_iff_right (f.suffix _ (by omega) (by omega)),and_iff_right (f.suffix _ (by omega) (by omega))]
    omega
  by_cases d : x=c-3
  · refine ⟨c-4,by omega,by omega,(row _ (by omega) (by omega)).mpr ⟨f.suffix _ (by omega) (by omega),by omega⟩,
      (first _ (by omega) (by omega) (by omega)).weaken (by omega),?_⟩
    intro z l v p;have := (row z (by omega) v).mp p;omega
  refine ⟨c-3,by omega,by omega,(row _ (by omega) (by omega)).mpr ⟨f.suffix _ (by omega) (by omega),by omega⟩,
    ?_,by intros;omega⟩
  have j := (first x (by omega) (by omega) (by omega)).skip
    (fun p=>((row _ (by omega) (by omega)).mp p).2 rfl)
  apply (j.weaken (by omega : 2≤3)).extend (by omega) (by omega) (by omega) _ (by omega)
  intro z l v o
  rw [row _ (by omega) (by omega),row _ (by omega) (by omega),
    and_iff_right (f.suffix _ (by omega) (by omega)),and_iff_right (f.suffix _ (by omega) (by omega))]
  omega
#print axioms Crest.trace
end
end NearPass.Index
