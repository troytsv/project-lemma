import ArchWords
namespace Current.Wide.Arch
open Interval Watch
noncomputable section
variable {a c k n i j r h g m u t x y b : Nat} {P Q : Pos}
open Pins
def Fits (p : Page) (h : Sheet) (l : List Tile) (w : List Ink) :=
  Wired p l ∧ Valid mark (code Crest.key) h l ∧ Printed l w

def Seq (p : Page) (h : Sheet) (l : List Tile) (w : List Ink) (q : Page) (g : Sheet) :=
  ∀ v z, Fits q g v z → Fits p h (l++v) (w++z)

variable {p q r : Page} {f g' h' : Sheet} {d : Role} {op : Nat}
         {u v : List Tile} {m' n' : List Ink}

theorem Seq.append (s : Seq p f u m' q g') (j : Seq q g' v n' r h') :
    Seq p f (u++v) (m'++n') r h' := by
  intro w l t
  rw [List.append_assoc,List.append_assoc]
  exact s _ _ (j _ _ t)

theorem empty : Seq p f [] [] p f := fun _ _ h=>h

theorem trusted (e : Wide.final p=true) (z : ending mark f=true) :
    Fits p f [] [] := ⟨.stop e,.stop z,.nil⟩

theorem Seq.done (s : Seq p f u m' q g') (e : Wide.final q=true) (z : ending mark g'=true) :
    Fits p f u m' := by simpa only [List.append_nil] using s _ _ (trusted e z)

theorem bitAt (e : Edge t d p q q) (a₁ : Next mark op t d f g' g')
    (o : Crest.key d=op) (h : d.site=true) (x : Nat)
    (s : Seq q g' u m' r h') : Seq p f (⟨t,d,x⟩::u) (⟨d,x,false⟩::m') r h' := by
  intro k l v
  rw [←o] at a₁
  obtain ⟨w,j,b⟩:=s _ _ v
  exact ⟨.more e (by intro z _;cases z <;>exact w),.step a₁ (by intro z _;cases z <;>exact j),
     .bit (i:=⟨d,x,false⟩) h b⟩

theorem exitAt (e : Edge t branch p q r) (a₁ : Next mark 0 t branch f g' h') :
    Seq p f [⟨t,branch,0⟩] [] q g' := by
  rintro k l ⟨w,j,b⟩
  rw [←Crest.keySkip] at a₁
  refine ⟨.more e ?_,.step a₁ ?_,.skip b⟩
  · intro z k;have d : z=false:=k rfl;subst z;exact w
  intro z k;have d : z=false:=k rfl;subst z;exact j

theorem loopAt (e : Edge t branch p q r) (a₁ : Next mark 0 t branch f g' h') :
    Seq p f [⟨t,branch,1⟩] [] r h' := by
  rintro k l ⟨w,j,b⟩
  rw [←Crest.keySkip] at a₁
  refine ⟨.more e ?_,.step a₁ ?_,.skip b⟩
  · intro z k;have d : z=true:=k rfl;subst z;exact w
  intro z k;have d : z=true:=k rfl;subst z;exact j
#print axioms loopAt
end
end Current.Wide.Arch

