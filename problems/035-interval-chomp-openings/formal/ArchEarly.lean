import ArchEdge
namespace Current.Wide.Arch
open Interval Watch
noncomputable section
variable {a c k n i j r h g m u t x y b : Nat} {P Q : Pos}
theorem alarmAt (s : Size a c k n) (h : Ready a c P) {d e : Bool}
    (l : Low P (2*a) (2*a+(n+1)) d) (g : High P (2*a+k+1) (3*a) e) (u : i≤k) :
    Gap.test a c (cut a c P (a+i)) ↔
      Possible a k n P 0 i true false ∧ (d.toNat+e.toNat+bit P (3*a))%2=0 := by
  obtain ⟨hl,hm,hn,hz,hf⟩:=counts s h u
  have o:=s.odd
  constructor
  · rintro (⟨v,_⟩|⟨t,r,q,y,z,j,b,p⟩)
    · omega
    have v:=need s h u r
    rw [hm] at t
    have w : 0<i := by
      obtain ⟨_,_,_,_⟩:=popPoint (P:=P) (l:=2*a) (r:=2*a+i) (by omega)
      omega
    rw [hn] at r
    rw [hz v] at q
    rw [hl,hf w v] at p
    have α:=least s v l y j
    have β:=greatest s v g z b
    exact ⟨⟨w,v,r,t,q⟩,by omega⟩
  rintro ⟨⟨w,v,r,t,q⟩,p⟩
  change 1≤i at w
  change pop P (2*a+0) (2*a+i)%2=1 at t
  change pop P (3*a+1) (3*a+i)%2=0 at q
  have m : Gap.M a c (cut a c P (a+i))%2=1 := by rw [hm];exact t
  have n' : Gap.N a c (cut a c P (a+i))%2=1 := by rw [hn];exact r
  refine .inr ⟨m,n',by rw [hz v,q],?_⟩
  let Q:=cut a c P (a+i)
  obtain ⟨y,b⟩ : ∃ y, Gap.Least a c Q y := popMin (show Gap.M a c Q≠0 by change Gap.M a c Q%2=1 at m;omega)
  obtain ⟨z,f⟩ : ∃ z, Gap.Last a c Q z := Gap.popmax (show Gap.N a c Q≠0 by change Gap.N a c Q%2=1 at n';omega)
  have α:=least s v l y b
  have β:=greatest s v g z f
  refine ⟨y,z,b,f,?_⟩
  rw [hl,hf w v];omega

theorem early (s : Size a c k n) (h : Ready a c P) {d e : Bool}
    (l : Low P (2*a) (2*a+(n+1)) d) (g : High P (2*a+k+1) (3*a) e) :
    Early a c P ↔ (∃ i, Possible a k n P 0 i true false) ∧
      (d.toNat+e.toNat+bit P (3*a))%2=0 := by
  have r:=s.region
  have :=s.offset;have :=s.sum;have :=s.wide;have :=s.big
  have eq (i) (u : i≤k) :
      goodAt a c off P (a+i) ↔
        Possible a k n P 0 i true false ∧ (d.toNat+e.toNat+bit P (3*a))%2=0 := by
    unfold goodAt
    rw [and_iff_right (h.gen _ (by omega) (by omega)),← CheckTail.transfer r,
      Gap.missing r (closedCut h.ok r _) ⟨a+i,by omega,by omega,fun y=>y.2 (.inl rfl)⟩,
      alarmAt s h l g u]
  constructor
  · rintro ⟨x,b,t⟩
    obtain ⟨pos,j⟩:=h.ok.1 x t.1
    rw [←Physical.monoid r.2.1,Interval.member r] at j
    obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (show a≤x by omega)
    have p:=(eq i (by omega)).mp t
    exact ⟨⟨i,p.1⟩,p.2⟩
  rintro ⟨⟨i,p⟩,b⟩
  have :=p.2.1
  exact ⟨a+i,by omega,(eq i (by omega)).mpr ⟨p,b⟩⟩
#print axioms early
end
end Current.Wide.Arch

