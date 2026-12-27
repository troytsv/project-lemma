import EightQuietVShift
import EightQuietVParts
namespace Interval.Eight.Little
open Cube
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 2200000
variable {a g w t j d y i n v u h s x e r b : Nat} {P Q:Board}

theorem State.plain (b:State a 0 u e n P) (o:a%2=1) (hg:g=3∨g=4) :
    Loss a 8 (Regular.mark a g) P ↔ read g 0 u e n := by
  have q:P=clip a P:=by
    funext i;apply propext;constructor
    · intro p;refine ⟨p,?_⟩
      by_cases l:i<2*a
      · exact l
      have w:=b.high (i:=i-2*a) (by rwa [show 2*a+(i-2*a)=i by omega])
      unfold run at w;simp at w
    exact And.left
  obtain ⟨s,k,t⟩:=b.shape
  rw [q,Tower.loss b.lo o hg b.row k,read,code,ite_eq_left rfl,←t,
    sheet_at hg (Tower.kind_lt k) b.nsize]

theorem State.result (o:a%2=1) (hg:g=3∨g=4) (b:State a v u e n P) :
    Loss a 8 (Regular.mark a g) P ↔ read g v u e n := by
  induction z:Interval.count P (2*a+5) using Nat.strongRecOn generalizing P v u e n with
  | ind z ih =>
    by_cases d:v=0
    · subst v;exact b.plain o hg
    have sub:∀ {x w t r j},P x→State a w t r j (cut a 8 P x)→
      (Loss a 8 (Regular.mark a g) (cut a 8 P x) ↔ read g w t r j):=
      fun p s=>ih _ (z ▸ dropSize a 8 p _ (b.cap _ p)) s rfl
    have lo:=b.lo;have lim:=b.limits
    have up : (soft g v u e n ∨ hard g v u e n) ↔
        ∃ x,a≤x ∧ goodAt a 8 (Regular.mark a g) P x := by
      constructor
      · rintro ((⟨j,l,t,r⟩|⟨i,l,t,r⟩)|(⟨h,r⟩|⟨i,l,t,r⟩))
        · have p:=(b.vbit l).mp t
          exact ⟨_,by omega,p,(sub p (b.downV l p)).mpr r⟩
        · have p:=(b.ubit l).mp t
          exact ⟨_,by omega,p,(sub p (b.downU l p)).mpr r⟩
        · obtain ⟨x,l,t,p⟩:=popPoint (show pop P (a+width v) (2*a-7)≠0 by rw [←b.eeq];omega)
          exact ⟨x,by omega,p,(sub p (b.downE l t p)).mpr r⟩
        have p:=(b.nbit l).mp t
        exact ⟨2*a-7+i,by omega,p,(sub p (b.downN l p)).mpr r⟩
      rintro ⟨x,l,p,t⟩
      have h:=b.cap _ p
      by_cases c:2*a≤x
      · obtain ⟨j,y,rfl⟩:∃j,j<5 ∧ x=2*a+j:=⟨x-2*a,by omega,by omega⟩
        exact .inl (.inl ⟨_,y,(b.vbit y).mpr p,(sub p (b.downV y p)).mp t⟩)
      by_cases r:x<a+width v
      · obtain ⟨i,y,rfl⟩:∃i,i<width v ∧ x=a+i:=⟨x-a,by omega,by omega⟩
        exact .inl (.inr ⟨_,y,(b.ubit y).mpr p,(sub p (b.downU y p)).mp t⟩)
      by_cases q:x<2*a-7
      · have k:=popDrop (Q:=cut a 8 P x) (show a+width v≤x by omega) q p
          (by intro j r k;rw [cut];apply and_congr_right;intro _;unfold D;omega)
        rw [←b.eeq] at k
        exact .inr (.inl ⟨by omega,(sub p (b.downE (by omega) q p)).mp t⟩)
      obtain ⟨i,y,rfl⟩:∃i,i<7 ∧ x=2*a-7+i:=⟨x-(2*a-7),by omega,by omega⟩
      exact .inr (.inr ⟨_,y,(b.nbit y).mpr p,(sub p (b.downN y p)).mp t⟩)
    rw [recursion,and_iff_right (b.noMark hg),b.arithmetic hg (by omega),
      ←or_assoc,←or_assoc,or_assoc (a:=near g v u n),
      b.before o hg,up]
    apply not_congr
    constructor
    · rintro ⟨x,p⟩
      by_cases h:x<a
      · exact .inl ⟨_,h,p⟩
      exact .inr ⟨_,by omega,p⟩
    rintro (⟨x,_,p⟩|⟨x,_,p⟩) <;>exact ⟨x,p⟩

theorem loss (lo:31≤a) (o:a%2=1) (hg:g=3∨g=4)
    (front:Front a 8 allPts 0 P) (full:∀x,x<a→P x) (cap:∀z,P z→z<2*a+5) :
    Loss a 8 (Regular.mark a g) P ↔ read g (Jet.digits P (2*a) 5)
      (Jet.digits P a (width (Jet.digits P (2*a) 5))) (pop P (a+width (Jet.digits P (2*a) 5)) (2*a-7))
      (Jet.digits P (2*a-7) 7) :=
  State.result o hg ⟨lo,front,full,cap,rfl,rfl,rfl,rfl⟩
#print axioms loss

end
end Interval.Eight.Little
