import GapPassBPosEdge
namespace Screen.Coast.Wing.BPos
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
variable {a c k n i j r x y z t b v : Nat} {P Q R : Board}
set_option maxHeartbeats 2700000
set_option maxRecDepth 5000
open Narrow GapPass.Bridge

theorem Path.loss (s:Bounds a c k n) (p:Path a c k n i j P) : Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  induction t:count P (6*a) using Nat.strongRecOn generalizing P with
  | ind m ih =>
    have :=p.idx
    refine recursion.mpr ⟨id,?_⟩
    rintro ⟨x,q,h⟩
    have cap:=p.bound s x q
    by_cases l:x≤3*a
    · exact allLow s p.f ((p.q 0 (by omega)).mpr (by omega))
        ((p.q 1 (by omega)).mpr (by omega)) ((p.q _ (by omega)).mpr (by omega)) _ l ⟨q,h⟩
    by_cases b:5*a≤x
    · obtain ⟨y,z,v,w,d⟩:=popOther (by omega) (by omega) q p.be
      have k:=size_down (Q:=duo a c P x y) (fun _ p=>p.1.1) q (fun d=>d.1.2 (.inl rfl)) (6*a) (by omega)
      apply (recursion.mp h).2
      refine ⟨_,⟨w,by unfold D;omega⟩,ih _ (t ▸ k) (P:=duo a c P x y)
        ⟨CrestPass.kept s.toSize p.f (by omega) (by omega),p.idx,?_,?_,fun z e=>p.cap z e.1.1,?_⟩ rfl⟩
      · intro u l;unfold duo cut D;rw [p.q _ l];omega
      · intro u l r;unfold duo cut D;rw [p.top _ l r];omega
      have dx:=popDrop (Q:=cut a c P x) (by omega:5*a+1≤x) (by omega:x<5*a+i) q
        (by intro z l u;unfold cut D;exact and_congr_right fun _=>by omega)
      have dy:=popDrop (Q:=duo a c P x y) z v (show cut a c P x y from ⟨w,by unfold D;omega⟩)
        (by intro z l u;unfold duo cut D;exact and_congr_right fun _=>by omega)
      have :=p.be;omega
    have a':=p.trail s
    have out {x y:Nat} (r:Answer a c (trim a P) x y)
        (clear:∀ z, 5*a<z → z<5*a+i → D a c x z ∨ D a c y z) : ¬goodAt a c off P x:=
      (p.lift s r clear).reject
    by_cases r:4*a<x
    · by_cases z:x<4*a+i
      · obtain ⟨v,rfl⟩:=Nat.exists_eq_add_of_le (by omega:4*a≤x)
        exact out ((a'.cross s (x:=v) (t:=n+v) (by omega) (by omega) (by omega) (by omega)).flip
          (by unfold D;omega)) (by intros;unfold D;omega) ⟨q,h⟩
      exact out ((a'.wing s (by omega) (by omega) ⟨q,by omega⟩).flip (by unfold D;omega))
        (by intros;unfold D;omega) ⟨q,h⟩
    by_cases u:x=4*a
    · subst x
      by_cases z:j=n-1
      · exact out ((a'.stitch s z).flip (by unfold D;omega)) (by intros;unfold D;omega) ⟨q,h⟩
      rw [show 4*a=3*a+(k+n+1) by omega] at q h
      exact out ((a'.tower s (t:=n) (by omega) (by omega) (by omega) (by omega)).flip
        (by unfold D;omega)) (by intros;unfold D;omega) ⟨q,h⟩
    obtain ⟨v,rfl⟩:=Nat.exists_eq_add_of_le (by omega:3*a≤x)
    by_cases z:v=1
    · subst v
      obtain ⟨y,d,r,w⟩ : ∃ y,4*a+k+i<y ∧ y<5*a ∧ P y:=by
        by_cases j':j=n
        · exact ⟨4*a+k+(n-1),by omega,by omega,(p.top _ (by omega) (by omega)).mpr (by omega)⟩
        exact ⟨4*a+k+n,by omega,by omega,(p.top _ (by omega) (by omega)).mpr (by omega)⟩
      exact out (a'.wing s d r ⟨w,r⟩) (by intros;unfold D;omega) ⟨q,h⟩
    by_cases g:n<v
    · by_cases y:v≤k+i+1
      · exact out (a'.cross s (x:=1) (by omega) (by omega) (by omega) y) (by intros;unfold D;omega) ⟨q,h⟩
      obtain ⟨d,rfl⟩:=Nat.exists_eq_add_of_le (by omega:k≤v)
      by_cases z:d%2=0 ∧ d≤j
      · exact out (a'.tower s (by omega) (by omega) z.1 z.2) (by intros;unfold D;omega) ⟨q,h⟩
      exact out (a'.cliff s (by omega) (by omega) (by omega)) (by intros;unfold D;omega) ⟨q,h⟩
    by_cases y:v=n-1 ∧ j=n-1
    · rw [y.1] at q h;exact out (a'.stitch s y.2) (by intros;unfold D;omega) ⟨q,h⟩
    by_cases d:v=n ∨ v%2=1
    · exact out (a'.slant s (by omega) (by omega) (by omega)) (by intros;unfold D;omega) ⟨q,h⟩
    have vi:=(p.q v (by omega)).mp q
    by_cases e:max i v+1≠j
    · exact out (a'.beach s (by omega) (by omega) (by omega) vi e) (by intros;unfold D;omega) ⟨q,h⟩
    exact (p.edge s (by omega) (by omega) (by omega) vi (by omega)).reject ⟨q,h⟩

#print axioms Path.loss
end
end Screen.Coast.Wing.BPos
