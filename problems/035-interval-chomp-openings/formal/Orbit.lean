import TwinStrategy
namespace Twins
open JournalSix Fixed Interval
noncomputable section
variable {a c i k h q d n u t j v w : Nat} {P : Board}


variable {x : Node} {g : Fork} {b : Nat} {t0 : Bool}

def fabric (i h q d b n : Nat) (tips : Bool) (x : Node) :=
  Cloth i h q d b x ∧ (terminal q x → tips=true) ∧
  (x.up=true → x.t<q → x.t≤n)

theorem setup (u : Loom i h q d b) (p : Placed i h q d b g)
    (e : g.n=g.value) (z : t0=true → ¬g.openTop) (n : Nat) :
    Ready i h q d b g (fabric i h q d b n t0) := by
  refine ⟨p,e,fun _ h => h.1,fun x h => ⟨u.like h.1,h.2⟩,fun x h f => z (h.2.1 f)⟩

theorem pieces (i h : Nat) (g : Fork) (x : Node) :
    inner i h g x ↔
      (x.up=false ∧ x.t<g.n ∧ x.j=i) ∨
      (x.up=true ∧ x.t<g.l ∧ x.j=h) ∨
      (g.u=true ∧ x=⟨true,0,h-2⟩) ∨
      (g.v=true ∧ x=⟨true,0,h-1⟩) ∨
      (g.z=true ∧ x=⟨true,1,h-2⟩) := by
  constructor
  · rintro ⟨z,v,rfl⟩
    cases z <;> simp [place,Fork.fits] at * <;> grind
  rcases x with ⟨b,t,j⟩
  rintro (⟨rfl,d,rfl⟩|⟨rfl,d,rfl⟩|⟨z,f⟩|⟨z,f⟩|⟨z,f⟩)
  · exact ⟨.reply _,d,rfl⟩
  · exact ⟨.row _,d,rfl⟩
  · exact ⟨.one,z,f⟩
  · exact ⟨.two,z,f⟩
  exact ⟨.join,z,f⟩

structure Narrow (a c i k h q d : Nat) : Prop extends Shape a c i k h q d where
  long : 2≤q
  lo : i%2=1
  hi : h%2=1
  tip : d%2=1

theorem Narrow.fabricates (s : Narrow a c i k h q d) (l : b<h) (e : b%2=0) :
    Loom i h q d b := by
  have := s.sides; have := s.rem
  exact ⟨s.lo,s.hi,s.tip,e,l,by omega⟩

theorem Narrow.lowerTip (s : Narrow a c i k h q d) (p : d≤i) :
    Answer a c (a+i) (num a k i ⟨false,q,i⟩) := by
  have l := s.left;have r := s.right; have g := s.long
  have u := s.fabricates (b:=h-1) (by omega) (by have := s.hi;omega)
  let G : Fork := ⟨q,false,false,false,q⟩
  have v : Placed i h q d (h-1) G := by
    refine ⟨by simp [G,Fork.sound],?_,?_,l,r⟩ <;>
      intro x b <;> cases x <;> simp [G,place,Inside,Fork.fits] at * <;> omega
  have v0 := setup u v (by simp [G,Fork.value]) (t0:=false) (by simp) q
  apply s.toShape.returns u (x:=⟨false,q,i⟩) (by simp [Inside];omega) v0
  rintro ⟨b,t,j⟩
  cases b <;>
    simp [game,pieces,G,fabric,Cloth,Inside,terminal,Below,Node.mk.injEq] <;> omega


end
end Twins
