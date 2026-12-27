import NearLineMiddleFringeIsleLoop
namespace NearPass.Index
open Interval NearRim Hall Band Anchor Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q R : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500

open Fold Switch

theorem h6Law (s:Size a c) (sl:IsleStepLaw a c) (fl:IsleFour a c) (os:OpenSix a c) :
    H6Law a c:=by
  intro i u t P f
  induction b:weight a c P using Nat.strongRecOn generalizing P u with
  | ind n ih =>
    have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl;have :=f.pos;have :=f.oddU;have :=f.sep;obtain ⟨o,hi⟩:=f.inner
    apply recursion.mpr;refine ⟨id,?_⟩
    rintro ⟨x,p⟩
    by_cases w:x<3*a ∨ 3*a+(c-2)≤x
    · exact sl f.toIsleSix (f.notBad s) (f.oddWeight s) (.inl f.gap)
        (fun g=>False.elim (f.gap g)) (fun t=>f.early s) w p
    by_cases l:x<3*a+u
    · have d:3*a+1≤x:=by
        apply Classical.byContradiction;intro d
        have :=p.1;rw [show x=3*a by omega] at this;exact f.gap this
      obtain ⟨z,g,h,e,q,r,m⟩:=f.before.mate p.1 d l (by omega)
      have eq:weight a c (duo a c P z (z+1))+2=weight a c P:=
        duoCount q r (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) c
      have j:=both q r (by omega) (by omega) (by omega)
        (ih _ (by rw [←b,←eq];omega) (f.keep s g h e) rfl)
      rcases m with rfl|rfl
      · exact refute j.1 p
      exact refute j.2 p
    by_cases d:x=3*a+u
    · subst x;exact f.start s fl p
    obtain ⟨y,rfl⟩:=Nat.exists_eq_add_of_le (show 3*a≤x by omega)
    rcases f.turn s os (by omega) (by omega) p.1 with j|⟨z,q,j,g,h⟩
    · exact j p.2
    have eq:weight a c (duo a c P (3*a+y) z)+2=weight a c P:=
      duoCount p.1 q.1 (fun e=>q.2 (.inl e)) (by omega) (by omega) g h (by omega) c
    exact Hall.done q (ih (weight a c (duo a c P (3*a+y) z)) (by rw [←b,←eq];omega) j rfl) p.2

theorem islandFull (s:Size a c) (sl:IsleStepLaw a c) (fl:IsleFour a c) (os:OpenSix a c)
    (l:k a c+3≤i) (v:i<a-4) (o:Inner c t) : LowDLaw a c i 7 t false:=
  fullOpen s os (h6Law s sl fl os) l v o

#print axioms islandFull
#print axioms minusOpen
#print axioms h6Law

end
end NearPass.Index
