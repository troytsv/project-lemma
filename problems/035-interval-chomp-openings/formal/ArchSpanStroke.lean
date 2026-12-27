import ArchSpanStart
namespace Current.Wide.Arch
open Interval Watch
noncomputable section
variable {a c k n i j r h g m u t x y b : Nat} {P Q : Pos}
namespace Span
open Current.Wide.Arch.Gate
set_option maxHeartbeats 1550000
variable {d L e z p : Nat}

theorem lowerStroke (s : Data a c k n) (l : lo a k≤x) (d : x≤hi a) (p : P x) :
    left a k (cut a c P x) + 1=left a k P ∧ mid a k (cut a c P x)=mid a k P := by
  have :=s.ranges
  rw [leftCount s,leftCount s]
  exact ⟨popDrop l (by omega) p fun i u t=>and_congr_right fun _=>by unfold D;omega,
    popEq fun i u t=>and_iff_left (by unfold D;omega)⟩

theorem highStroke (s : Data a c k n) (l : lo a k+a≤x) (d : x<hi a+a) (p : P x) :
    (cut a c P x (hi a) ↔ P (hi a)) ∧ v a k (cut a c P x)=v a k P ∧
    left a k (cut a c P x)=left a k P ∧ mid a k (cut a c P x)=mid a k P ∧
    w a k (cut a c P x)+1=w a k P := by
  have :=s.ranges
  rw [leftCount s,leftCount s]
  exact ⟨and_iff_left (by unfold D;omega),popEq fun i u t=>and_iff_left (by unfold D;omega),
    popEq fun i u t=>and_iff_left (by unfold D;omega),popEq fun i u t=>and_iff_left (by unfold D;omega),
    popDrop l d p fun i u t=>and_congr_right fun _=>by unfold D;omega⟩

theorem pass (s : Data a c k n) (l : hi a<x) (d : x<lo a k+a) (p : P x) :
    (cut a c P x (hi a) ↔ P (hi a)) ∧ v a k (cut a c P x)=v a k P ∧
    left a k (cut a c P x)=left a k P ∧ mid a k (cut a c P x)+1=mid a k P ∧
    w a k (cut a c P x)=w a k P := by
  have :=s.ranges
  rw [leftCount s,leftCount s]
  exact ⟨and_iff_left (by unfold D;omega),popEq fun i u t=>and_iff_left (by unfold D;omega),
    popEq fun i u t=>and_iff_left (by unfold D;omega),
    popDrop l d p fun i u t=>and_congr_right fun _=>by unfold D;omega,
    popEq fun i u t=>and_iff_left (by unfold D;omega)⟩

theorem past (s : Data a c k n) (l : hi a+a≤x) :
    (cut a c P x (hi a) ↔ P (hi a)) ∧ v a k (cut a c P x)=v a k P ∧
    left a k (cut a c P x)=left a k P ∧ mid a k (cut a c P x)=mid a k P ∧
    w a k (cut a c P x)=w a k P := by
  have :=s.ranges
  rw [leftCount s,leftCount s]
  exact ⟨and_iff_left (by unfold D;omega),popEq fun i u t=>and_iff_left (by unfold D;omega),
    popEq fun i u t=>and_iff_left (by unfold D;omega),popEq fun i u t=>and_iff_left (by unfold D;omega),
    popEq fun i u t=>and_iff_left (by unfold D;omega)⟩

theorem avoid (s : Data a c k n) (h : Bare a c k P) (z : base a k P) :
    ¬moveTo a c k P (base a k) := by
  rintro ⟨x,l,p,f⟩
  have d:=h.bound x p
  have :=s.ranges
  by_cases b : hi a<x
  · by_cases e:x<lo a k+a
    · obtain ⟨_,_,e₁,e₂,e₃⟩:=pass s b e p
      have :=z.unfold;have :=f.unfold;omega
    obtain ⟨ef,_,e₁,e₂,e₃⟩:=highStroke s (by omega) d p
    have tf:=f.unfold;rw [ef] at tf
    rcases z.unfold with q|⟨g,l₁,t₁,t₂⟩|⟨g,l₁,t₁,t₂⟩ <;>
      rcases tf with u|⟨g',l₂,m₂,w₂⟩|⟨g',l₂,m₂,w₂⟩ <;> first | contradiction | omega
  obtain ⟨j,w⟩:=lowerStroke s l (by omega) p
  rcases z.unfold with z|⟨d₁,t,d₂,d₃⟩|⟨d₁,t,d₂,i,u,r⟩
  · have :=f.unfold;omega
  · rcases f.unfold with q|q|⟨g,h₁,h₂,_⟩
    · omega
    · omega
    have y:x=hi a:=Classical.byContradiction fun e=>h₁ ⟨t,by unfold D;omega⟩
    subst x;rw [topV s.toSize t] at h₂;omega
  rcases f.unfold with q|⟨_,v,_⟩|⟨_,_,w₁,i',t',g⟩
  · omega
  · exact t v.1
  have y:x≠hi a:=fun e=>t (e ▸ p)
  have m:=(takeV s.toSize l (by omega) p).2.2.2
  rw [ite_eq_right y] at m
  by_cases e:i<x
  · have :=(u.remains s.toSize e (by omega) p).unique t';omega
  have :=u.clear s.toSize l (by omega) p;omega
#print axioms avoid
end Span
end
end Current.Wide.Arch

