import CoastPassHChannel
namespace Screen.DuoPass.Film.High
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass Screen.Coast Screen.Coast.Narrow Screen.DuoPass.FifthHigh
noncomputable section
variable {a c k m n i j r x y z t b u v : Nat} {P Q W R G : Board}
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
variable {d g : Nat} {B : Board}
variable {h:Nat}
open Dawn

theorem Channel.loss (s:Bounds a c k m) (law:NestLaw a c k m) (early:Early a c k m)
    (p:Channel a c k m g h P) : Loss a c off P := by
  induction n:count P (5*a) using Nat.strongRecOn generalizing P with
  | ind _ ih =>
    have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e;have :=p.l;have :=p.u;have :=p.range;have :=p.par
    refine Interval.recursion.mpr ⟨id,?_⟩
    rintro ⟨x,w,z⟩
    by_cases b:x≤3*a
    · exact allLow s p.f p.q0 p.q1 (p.mid _ (by omega) (by omega)) x b ⟨w,z⟩
    by_cases one:x=3*a+1
    · subst x
      have o:=p.o;unfold ys at o
      obtain ⟨y,l,u,r⟩:=popPoint (by omega:pop P (4*a+k+1) (5*a)≠0)
      exact (p.pair s law _ (by omega) r).reject ⟨w,z⟩
    by_cases since:4*a+k<x
    · have :=p.cap _ w (by omega)
      exact ((p.pair s law _ since w).flip (by unfold D;omega)).reject ⟨w,z⟩
    by_cases top:4*a<x
    · by_cases e:x=4*a+1
      · subst x;exact (p.xOne s).reject ⟨w,z⟩
      have b:=p.cap x w top
      have even:pop P (4*a+2) (4*a+m+1)%2=0:=by
        have v:=p.e
        rw [Rim.popAdd _ (j:=4*a+2) (by omega) (by omega),
          popSingle (by omega) (by omega) p.tip (by intro j l u p;omega)] at v;omega
      obtain ⟨y,l,u,r,d⟩:=popOther (by omega:4*a+2≤x) (by omega) w even
      obtain ⟨q,a₀,sub⟩:=Narrow.upperPair (a:=a) top (by omega) (by omega) (by omega) w r d.symm c
      have dec:=size_down (Q:=duo a c P x y) (fun _ p=>p.1.1) w
        (fun p=>p.1.2 (.inl rfl)) (5*a) (by omega)
      refine (Interval.recursion.mp z).2 ⟨y,⟨r,by unfold D;omega⟩,ih _ (n ▸ dec)
        ⟨⟨CrestPass.kept s.toSize p.f (by omega) (by omega),p.l,p.u,(q _ (by omega)).mpr p.q0,
          (q _ (by omega)).mpr p.q1,fun z v b=>(q _ (by omega)).mpr (p.mid z v b),
          fun t=>p.hm t.1.1,fun t=>p.gap t.1.1,(a₀ _ (by omega)).mpr ⟨p.tip,by omega⟩,
          fun z v=>p.cap z v.1.1,?_,?_,?_⟩,p.range,p.par,
          fun z v=>(q _ (by omega)).trans (p.q z v),fun y r=>p.bound y r.1.1⟩ rfl⟩
      · change hs a (cut a c (cut a c P x) y)%2=1
        rw [FifthHigh.extra (by omega),FifthHigh.extra top];exact p.d
      · have r':=sub (4*a+1) (4*a+m+1) (by omega) (by omega) (by omega) u (by omega)
        unfold duo at r';have :=p.e;omega
      unfold ys;rw [popEq (Q:=P)];exact p.o
      intro z l b;change duo a c P x y z ↔ _;rw [a₀ _ b,and_iff_left (by omega)]
    by_cases eq:x=4*a
    · subst x
      refine ((p.match s (k+(m-1)) (by omega) (by omega)
        ((p.q _ (by omega)).mpr (by omega)) (by omega) ?_).flip (by unfold D;omega)).reject ⟨w,z⟩
      unfold ys;rw [popEq (Q:=P)];exact p.o
      intro y l u;apply and_iff_left_of_imp;intro r;have :=p.bound y r (by omega);unfold D;omega
    obtain ⟨x,rfl⟩:=Nat.exists_eq_add_of_le (by omega:3*a≤x)
    by_cases ev:ys a k (cut a c P (3*a+x))%2=0
    · exact (p.air s _ (by omega) (by omega) w ev).reject ⟨w,z⟩
    by_cases all:x=2 ∨ g<x
    · exact (p.match s _ (by omega) (by omega) w all (by omega)).reject ⟨w,z⟩
    have ne:x≠g:=by intro b;subst x;exact p.gap w
    refine early (i:=g-1) (h:=h) (t:=x) p.f (by omega) (by omega) (by omega) (by omega)
       (by omega) ?_ ?_ p.tip p.o (by omega) (by omega) ⟨w,z⟩
    · intro z h;rw [p.q _ h];omega
    intro y q l
    by_cases b:4*a+1<y
    · have :=p.bound y q b;omega
    omega

#print axioms Channel.loss
end
end Screen.DuoPass.Film.High
