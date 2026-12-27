import CoastPassHSourceH
namespace Screen.DuoPass.Film.High
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass Screen.Coast Screen.Coast.Narrow Screen.DuoPass.FifthHigh
noncomputable section
variable {a c k m n i j r x y z t b u v : Nat} {P Q W R G : Board}
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
variable {d g : Nat} {B : Board}

variable {h:Nat}
open FifthHigh.Fork
variable (s:Bounds a c k m) (p:Sounding a c k m i P)
include s p

theorem Sounding.lower (law:NestLaw a c k m) (early:Early a c k m)
    (x:Nat) (u:x≤4*a) : ¬goodAt a c off P x:=by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e;have :=p.lo;have :=p.hi;have :=p.e
  by_cases low:x≤3*a
  · exact allLow s p.f ((p.q 0 (by omega)).mpr (by omega))
      ((p.q 1 (by omega)).mpr (by omega)) ((p.q _ (by omega)).mpr (by omega)) x low
  by_cases one:x=3*a+1
  · subst x;exact (p.one s (p.full 2 (by omega) (by omega)) (by omega)).reject
  by_cases a₀:x=4*a
  · subst x;exact (p.capEnd s law early).reject
  by_cases h:x=4*a-2
  · subst x;exact (p.tip s).reject
  obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le (by omega:3*a≤x)
  by_cases ne:j=k+m
  · exact fun z=>(p.q j (by omega)).mp z.1 ne
  by_cases high:k+(i+2)≤j
  · obtain ⟨h,rfl⟩:=Nat.exists_eq_add_of_le (by omega:k≤j)
    exact p.headEdge s law early (by omega) (by omega)
  by_cases b:m-2≤j
  · by_cases last:j=m-2 ∧ P (4*a+k+(m-1))
    · apply (p.evenP s (by omega:4≤j) (by omega) (by omega) ?_).reject
      rw [popSingle (by omega) (by omega) last.2 (by intros;omega)]
    exact (p.center s b (by omega) (fun d p=>last ⟨d,p⟩)).reject
  by_cases e:j=2
  · subst j;exact (p.two s).reject
  by_cases r:pop P (4*a+k+j+1) (4*a+k+m)%2=0
  · exact (p.high s (by omega:2≤j) (by omega)
      ((p.sep j (by omega) (by omega)).resolve_right (by omega)) r).reject
  by_cases w:j%2=0
  · exact (p.evenP s (by omega:4≤j) (by omega) w (by omega)).reject
  by_cases v:pop P (4*a+1) (4*a+j)%2=1
  · exact (p.oddP s (by omega) (by omega) (by omega) v).reject
  exact p.cross s (by omega:3≤j) (by omega) (by omega) (by omega)

theorem Sounding.loss (law:NestLaw a c k m) (early:Early a c k m) : Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  induction ctr:count P (5*a) using Nat.strongRecOn generalizing P i with
  | ind _ ih =>
    refine Interval.recursion.mpr ⟨id,?_⟩
    rintro ⟨x,h,o⟩
    have :=p.cap x h
    by_cases low:x≤4*a
    · exact p.lower s law early x low ⟨h,o⟩
    by_cases one:x=4*a+1
    · subst x;exact ((p.two s).flip (by unfold D;omega)).reject ⟨h,o⟩
    by_cases hi:4*a+k+2≤x
    · exact ((p.one s h hi).flip (by unfold D;omega)).reject ⟨h,o⟩
    obtain ⟨y,j,q,r⟩:=p.rotate s _ h (by omega) (by omega)
    have dec:=size_down (Q:=duo a c P x y) (fun _ p=>p.1.1) h
      (fun w=>w.1.2 (.inl rfl)) (5*a) (by omega)
    exact (Interval.recursion.mp o).2 ⟨y,q,ih _ (ctr ▸ dec) r rfl⟩

#print axioms Sounding.lower
#print axioms Sounding.loss
end
end Screen.DuoPass.Film.High
