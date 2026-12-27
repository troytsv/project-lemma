import NearLineMiddlePassLive
namespace NearPass.Wing
open Interval NearRim Band Hall
noncomputable section
variable {a c x y i j l r z b t h m : Nat} {P Q : Board}
set_option maxHeartbeats 1300000


theorem nearPair (s : Size a c) (f : Frame a c P) (pos : 0<t) (lo : t≤c-1)
    (zone : ∀ z, P z → z<2*a+t ∨ 3*a≤z ∧ z<3*a+(c-1))
    (j : t≤i) (u : i<a) (p : P (a+i)) (q : P (2*a)) (b₀ : P a)
    (o : above a P%2=1) (e : T a P t%2=1) : pair a c P (a+i) (2*a) := by
  have := s.width;have := s.offset
  let Q := duo a c P (a+i) (2*a)
  have cnt : above a Q+1=above a P := by
    have k : above a Q=above a (cut a c P (a+i)) := cPop (by omega) (by omega)
    rw [k];exact dPop (by omega) (by omega) (by omega) p
  have g : ∀ z, Q z → z<2*a+t := by
    intro z q
    have := zone z q.1.1; have := q.2;unfold D at this;omega
  have eq : T a Q a+1=T a P t := by
    unfold T
    rw [Gap.add _ (j:=2*a+t) (by omega) (by omega),pop0 (l:=2*a+t) (by
      intro z l _ h;have := g z h;omega),Nat.add_zero]
    exact (dPop (by omega) (by omega) (by omega)
      (survives (x:=a+i) (a:=a) (c:=c) q (by omega) (by omega))).trans
      (cPop (by omega) (by omega))
  apply both p q (by omega) (by omega) (by omega)
  exact (common s).hall.near (duoFrame f (by omega) (by omega))
    (fun z p => by have := g z p;unfold k;omega)
    (survives (survives b₀ (by omega) (by omega)) (by omega) (by omega))
    (fun g=>g.2 (.inl rfl)) (show above a Q%2=0 by omega) (show T a Q a%2=0 by omega)

theorem oddOffset (_s : Size a c) (g : 0<r) (_w : r<c-2) (e : r%2=1)
    (o : P (2*a)) (p : pairs P (2*a+1) (2*a+r)) :
    T a P r%2=1 := by
  unfold T
  rw [Gap.add _ (j:=2*a+1) (by omega) (by omega),
    popSingle (l:=2*a) (r:=2*a+1) (by omega) (by omega) o (by intros;omega)]
  have := p.even (by omega);omega

theorem Live.near (s : Size a c) (f : Live a c r P) (j : c-2≤i) (u : i<a) (p : P (a+i)) :
    pair a c P (a+i) (2*a) := by
  have := s.offset;have := f.lt
  apply nearPair s f.toFrame (by omega) (by omega)
    (fun z p=>by have := f.zone z p;omega) j u p f.origin f.zero f.bb
  have g := oddOffset s f.pos f.lt f.odd f.origin f.cstep
  have := f.even;unfold T at *
  rw [Gap.add _ (j:=2*a+r) (by omega) (by omega)];omega

theorem Live.atZero (s : Size a c) (f : Live a c r P) :
    goodAt a c off (cut a c P a) (c-2) := by
  have := s.width;have := s.offset;have := f.odd
  obtain ⟨b,g,h,q,o,m⟩ := f.spare
  apply lowAttack (i:=0) s f.toFrame f.origin f.last f.left (by omega) f.zero
  right
  refine ⟨rfl,?_⟩
  by_cases v : pop P (a+1) (a+r)=0
  · refine ⟨b,by omega,h,q,o,?_⟩
    intro i j l p
    by_cases t : i<r
    · exact popVoid v (by omega) (by omega) p
    exact m i (by omega) l p
  obtain ⟨z,j,t,p,d⟩ := popMin v
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (by omega : a≤z)
  have u : i%2=1 := by
    by_cases k : i%2=1
    · exact k
    exact False.elim (d _ (by omega : a+1≤a+i-1) (by omega)
      ((f.bstep _ (by omega) (by omega) (by omega)).mpr (by rwa [Nat.sub_add_cancel (by omega)])))
  exact ⟨i,by omega,by omega,p,u,fun _ k v=>d _ (by omega) (by omega)⟩

end
end NearPass.Wing
