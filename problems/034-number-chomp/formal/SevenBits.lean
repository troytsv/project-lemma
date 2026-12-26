import WarpTable

/- The first legal number need not be a winning opening.
   Bits are listed in increasing order, beginning at zero. -/
namespace Chomp.Seven
open Numbers Series Actual Loom

def ordinary : Pool := fun i => i=0 ∨ 4≤i
def omitAt (x : Nat) : Pool := fun i => ordinary i ∧ i≠x

private theorem oldNum : Numerical ordinary 4 where
  zero := .inl rfl
  add := by unfold ordinary; intros; omega
  basic := ⟨.inr (by decide),by decide⟩
  least := by unfold safe ordinary; intros; omega
  tail := ⟨4,fun _ h => .inr h⟩

private theorem newNum (x : Nat) (l : 5≤x) (r : x<8) : Numerical (omitAt x) 4 where
  zero := ⟨oldNum.zero,by omega⟩
  add := by unfold omitAt ordinary; intros; omega
  basic := ⟨⟨oldNum.basic.1,by omega⟩,by decide⟩
  least := fun h => oldNum.least ⟨h.1.1,h.2⟩
  tail := ⟨8,fun _ h => ⟨.inr (by omega),by omega⟩⟩

private theorem six (i j : Nat) :
    above (omitAt 6) i j ↔ (j=i ∨ i+4≤j) ∧ j≠i+6 := by
  constructor
  · rintro ⟨z,p,e⟩
    unfold omitAt ordinary at p
    omega
  intro h
  exact ⟨j-i,by unfold omitAt ordinary;omega,by omega⟩

private theorem after5 : Losing (omitAt 6) (apery (omitAt 6) 5) := by
  have play (i : Nat) : safe (apery (omitAt 6) 5) i ↔ i=4 ∨ i=7 ∨ i=8 ∨ i=11 := by
    unfold safe apery remove
    rw [six]
    unfold omitAt ordinary
    omega
  apply Losing.make
  intro i a
  have p := (play i).mp a
  let j := if i<8 then 11-i else 19-i
  have v : (i=4 ∧ j=7) ∨ (i=7 ∧ j=4) ∨ (i=8 ∧ j=11) ∨ (i=11 ∧ j=8) := by
    unfold j
    split <;> omega
  have b := (play j).mpr (by omega)
  refine ⟨j,⟨⟨b.1,by rw [six];omega⟩,b.2⟩,?_⟩
  apply Losing.make
  rintro k ⟨⟨⟨c,d⟩,e⟩,f⟩
  have := (play k).mp ⟨c,f⟩
  rw [six] at d e
  have k' : (i=8 ∨ i=11) ∧ (k=4 ∨ k=7) := by omega
  have y := (play (11-k)).mpr (by omega)
  refine ⟨11-k,⟨⟨⟨⟨y.1,by rw [six];omega⟩,by rw [six];omega⟩,by rw [six];omega⟩,y.2⟩,?_⟩
  apply Losing.make
  rintro q ⟨⟨⟨⟨⟨t,z⟩,w⟩,n⟩,u⟩,l⟩
  have := (play q).mp ⟨t,l⟩
  rw [six] at z w n u
  omega

private theorem decode :
    decodeTable [false,true,true,true,false,false,true] = omitAt 6 := by
  funext i
  apply propext
  by_cases h : i<7
  · have : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [decodeTable,omitAt,ordinary]
  have a : ¬i<[false,true,true,true,false,false,true].length := by simpa using h
  rw [decodeTable,dite_eq_right a]
  exact ⟨fun _ => ⟨.inr (by omega),by omega⟩,fun _ => trivial⟩

theorem example_word :
    let S := decodeTable [false,true,true,true,false,false,true]
    Numerical S 4 ∧ ¬S 6 ∧ (∀ z, 7≤z → S z) ∧ starts S 5 ∧ ¬starts S 4 := by
  rw [decode]
  dsimp only
  have g := newNum 6 (by decide) (by decide)
  have z : Tail (omitAt 6) 6 := fun _ a => ⟨.inr (by omega),by omega⟩
  refine ⟨g,fun h => h.2 rfl,fun t a => z t a,
    (opening g z 5).mpr ⟨⟨⟨.inr (by decide),by decide⟩,by decide⟩,after5⟩,?_⟩
  intro h
  have l := ((opening g z 4).mp h).2
  have play (i : Nat) : safe (apery (omitAt 6) 4) i ↔ i=5 ∨ i=7 ∨ i=10 := by
    unfold safe apery remove
    rw [six]
    unfold omitAt ordinary
    omega
  apply losing_excludes l _ ((play 10).mpr (by decide))
  apply Losing.make
  rintro i ⟨⟨v,n⟩,e⟩
  have := (play i).mp ⟨v,e⟩
  rw [six] at n
  have t := (play (12-i)).mpr (by omega)
  refine ⟨12-i,⟨⟨⟨t.1,by rw [six];omega⟩,by rw [six];omega⟩,t.2⟩,?_⟩
  apply Losing.make
  rintro q ⟨⟨⟨⟨u₀,c⟩,y⟩,b₀⟩,y₀⟩
  have := (play q).mp ⟨u₀,y₀⟩
  rw [six] at c y b₀
  omega

end Chomp.Seven
