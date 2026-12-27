module

public import Proof.Flank

@[expose] public section

namespace Thin.Fold

theorem use_either {F G : Wire} {q} : Use (either F G) q ↔ Use F q ∨ Use G q := by
  constructor
  · rintro ⟨p,h|h⟩
    · exact .inl ⟨p,h⟩
    exact .inr ⟨p,h⟩
  rintro (⟨x,h⟩|⟨x,h⟩)
  · exact ⟨x,.inl h⟩
  exact ⟨x,.inr h⟩

namespace Flank
variable {r m a i : Int} {T : Door r} (S : Flank r m a T)

theorem firstFree : Apart S.prev S.after := by
  intro q h b
  obtain ⟨x,g,rfl⟩ := Batch.uses.mp h
  obtain ⟨y,f,e⟩ := Batch.uses.mp b
  have := T.back_ok g
  have := T.next_ok f
  simp only [Prod.mk.injEq] at e
  omega

theorem offset : Apart S.same (either S.prev S.after) := by
  intro q h b
  obtain ⟨x,_,rfl⟩ := Batch.uses.mp h
  rcases use_either.mp b with u|u
  · obtain ⟨y,_,e⟩ := Batch.uses.mp u
    exact S.bounds.2.2.2.2.2 (congrArg Prod.snd e)
  obtain ⟨y,_,e⟩ := Batch.uses.mp u
  exact S.bounds.2.2.2.2.2 (congrArg Prod.snd e)

theorem simple : Apart S.fasten S.extra := by
  intro q h b
  obtain ⟨x,d,rfl⟩ := Batch.uses.mp b
  rcases use_either.mp h with l|l
  · obtain ⟨y,g,e⟩ := Batch.uses.mp l
    have := T.main_ok g
    have := T.detour d
    simp only [Prod.mk.injEq,land] at e
    omega
  rcases use_either.mp l with s|s
  · obtain ⟨y,_,e⟩ := Batch.uses.mp s
    exact S.bounds.2.2.2.2.2 (congrArg Prod.snd e)
  obtain ⟨y,_,e⟩ := Batch.uses.mp s
  exact S.bounds.2.2.2.2.2 (congrArg Prod.snd e)

theorem span : Span r m a S.all :=
  (S.normal.span.join (S.before.span.join S.beyond.span S.firstFree) S.offset).join
    S.detours.span S.simple

theorem atRail (i : Int) : Tally (S.all (i,S.z)) (T.spend i) := by
  have h := S.bounds.2.2.2.2.1
  have a := T.amount i
  have b := T.limits (i+1)
  have c := T.limits (i-1)
  have d := T.limits i
  have sa : Tally (S.same (i,S.z)) (T.main i) := by
    apply S.normal.count
    apply amountSingle (e:=T.main) a.1 a.2
    intro j; simp [Ne.symm h,eq_comm]; rintro rfl; rfl
  have sb : Tally (S.prev (i,S.z)) (T.back (i+1)) := by
    apply S.before.count
    apply amountSingle (e:=T.back) b.1 b.2.1
    intro j; simp [Ne.symm h]
    constructor
    · rintro ⟨k,e⟩
      have y : j=i+1 := by omega
      exact ⟨y ▸ k,y⟩
    rintro ⟨k,rfl⟩
    exact ⟨k,by omega⟩
  have sc : Tally (S.after (i,S.z)) (T.next (i-1)) := by
    apply S.beyond.count
    apply amountSingle (e:=T.next) c.2.2.1 c.2.2.2.1
    intro j; simp [Ne.symm h]
    constructor
    · rintro ⟨k,e⟩
      have y : j=i-1 := by omega
      exact ⟨y ▸ k,y⟩
    rintro ⟨k,rfl⟩
    exact ⟨k,by omega⟩
  have sd : Tally (S.extra (i,S.z)) (T.bend i+T.bend (i-1)) := by
    apply S.detours.count
    let L := fun j => T.bend i=1 ∧ j=i
    let R := fun j => T.bend (i-1)=1 ∧ j=i-1
    have first : Tally L (T.bend i) :=
      amountSingle (e:=T.bend) d.2.2.2.2.1 d.2.2.2.2.2.1 (fun _ => Iff.rfl)
    have other : Tally R (T.bend (i-1)) :=
      amountSingle (e:=T.bend) c.2.2.2.2.1 c.2.2.2.2.2.1 (fun _ => Iff.rfl)
    apply (first.add other (fun _ x y => by unfold L at x;unfold R at y; omega)).eqv _ rfl
    intro j
    simp only [L,R,Prod.mk.injEq,and_true]
    constructor
    · rintro (⟨k,rfl⟩|⟨k,rfl⟩)
      · exact ⟨k,.inl rfl⟩
      exact ⟨k,.inr (by omega)⟩
    rintro ⟨e,p|p⟩
    · exact .inl ⟨p ▸ e,p.symm⟩
    have y : j=i-1 := by omega
    exact .inr ⟨y ▸ e,y⟩
  exact (S.simple.sum (S.offset.sum sa (S.firstFree.sum sb sc)) sd).eqv
    (fun _ => Iff.rfl) (by unfold Door.spend;omega)

theorem atStrip (i : Int) (l : 0≤i) (h : i≤r) : Tally (S.all (i,S.x)) (T.e i) := by
  have sep := S.bounds.2.2.2.2.1
  have a := T.amount i
  have b := T.limits i
  have sa : Tally (S.same (i,S.x)) (T.main i) := by
    apply S.normal.count
    apply amountSingle (e:=T.main) a.1 a.2
    intro j; simp [sep,eq_comm]; rintro rfl; rfl
  have sb : Tally (S.prev (i,S.x)) (T.back i) := by
    apply S.before.count
    apply amountSingle (e:=T.back) b.1 b.2.1
    intro j; simp [sep,eq_comm]; rintro rfl; rfl
  have sc : Tally (S.after (i,S.x)) (T.next i) := by
    apply S.beyond.count
    apply amountSingle (e:=T.next) b.2.2.1 b.2.2.2.1
    intro j; simp [sep,eq_comm]; rintro rfl; rfl
  have sd : Tally (S.extra (i,S.x)) 0 := by
    apply S.detours.count
    exact Tally.zero (by intro j; simp [sep])
  exact (S.simple.sum (S.offset.sum sa (S.firstFree.sum sb sc)) sd).eqv
    (fun _ => Iff.rfl) (by have := T.quota l h;omega)

theorem near {q p} (h : S.all p q) : (p.2=S.z ∨ p.2=S.x) ∧ (q.2=S.b ∨ q.2=S.c) := by
  rcases h with (e|e|e)|e
  all_goals
    obtain ⟨i,_,f,rfl⟩ := e
    rcases f with rfl|rfl <;> simp

theorem separate {i x : Int} (nz : x≠S.z) (nx : x≠S.x) : Tally (S.all (i,x)) 0 :=
  .zero fun _ h => (S.near h).1.elim nz nx

end Flank
end Thin.Fold
