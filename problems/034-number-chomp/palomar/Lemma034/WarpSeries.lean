module

public import Lemma034.WarpHue
public import Lemma034.Yarn

@[expose] public section

namespace Chomp.Loom
open Numbers Series Fan Exchange Box Spikes Actual Fence Band Circuit Garden Table
variable {Z : Chain.Net} {J d i j k a b p q r z x y : Nat}
variable {D : Grid Z} {N : Nat} {u : Cell → Nat} {f : Nat → Nat} {h : Block}
variable {r₁ r₂ : Row} {c v : Cell} {t l m n : Nat}
variable {S : Script D} {F : Lamp} {I O : Int}
open Marks4 Sparse
variable {h' : Block} {ε : Bool}
namespace Script

theorem markQuiet (S : Script D) (h : Block) (o : D.okay h') (ne : h'≠h) :
    S.turn h (S.quad h').a+S.turn h (S.quad h').k=(S.quad h').a+(S.quad h').k ∧
    S.dye h (S.quad h').a+S.dye h (S.quad h').k=0 := by
  have a : small S.A S.B (S.quad h').a := .inr (.inl ⟨_,S.pointCell o false,rfl⟩)
  have b : small S.A S.B (S.quad h').k := .inr (.inr (S.missingB o))
  constructor
  · have r := S.markRead o (S.slide h)
    rw [show S.slide h (.fresh h')=0 from rfl] at r
    have := runs a h
    have := runs b h
    omega
  exact (S.markRead o (inkOf h)).trans (by simp [inkOf,ne])

theorem formedAt (S : Script D) (b : Bool) (d : Nat) (v : S.B x) :
    formed S.A S.B D.copies (fun i => S.turn ⟨b,d,i⟩)
      (fun i => S.dye ⟨b,d,i⟩) x := by
  rcases v with ⟨z,p,rfl⟩
  rcases p with ⟨_,x,y,v,w,rfl⟩|⟨h,x,o,g,e⟩
  · exact .inl ⟨_,_,⟨x,v,rfl⟩,⟨y,w,rfl⟩,by omega⟩
  right
  refine ⟨_,(S.quad h).a,(S.quad h).k,⟨x,g,rfl⟩,
    ⟨_,S.pointCell o false,rfl⟩,S.missingB o,?_,?_⟩
  · have := S.missingVal o
    simp only [quad]
    omega
  intro i j _ _ c t
  have u : h=⟨b,d,i⟩ := Classical.byContradiction fun a => c (S.markQuiet _ o a)
  have w : h=⟨b,d,j⟩ := Classical.byContradiction fun a => t (S.markQuiet _ o a)
  exact congrArg Block.i (u.symm.trans w)

theorem bundle (S : Script D) (b : Bool) (q : d<5) :
    Repeat.SeriesData S.R (S.lowRow b) S.A S.B (scale D) S.lastRow D.copies (Repeat.width d)
      (fun i => S.quad ⟨b,d,i⟩) (fun i => S.turn ⟨b,d,i⟩) (fun i => S.dye ⟨b,d,i⟩) := by
  refine ⟨fun i a => S.hue (h:=⟨b,d,i⟩) ⟨q,a⟩,?_,fun _ => S.formedAt b d,
    fun i j => Lintel.spaced S b d i j q,fun _ _ => rfl,
    fun i a => S.short (h:=⟨b,d,i⟩) ⟨q,a⟩⟩
  rintro _ ⟨_,⟨c,v,rfl⟩,rfl⟩ i j _ _ a e
  have t : belongs ⟨b,d,i⟩ c := Classical.byContradiction fun m => a (S.uncharged v m)
  have r : belongs ⟨b,d,j⟩ c := Classical.byContradiction fun m => e (S.uncharged v m)
  exact congrArg Block.i (ownUnique t r)

theorem scales (S : Script D) :
    Repeat.scales (scale D) S.edge S.E S.W S.T (D.wing S.atCell) := by
  unfold Repeat.scales
  rw [S.view.num_tops]
  exact ⟨S.room,fun b _ q => ⟨_,_,_,_,_,by unfold Grid.copies;omega,S.bundle b q⟩⟩
end Script
end Chomp.Loom
