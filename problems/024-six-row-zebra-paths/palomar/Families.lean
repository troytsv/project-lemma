module

public import Deck
public import Decode

@[expose] public section


namespace Weave
open Strip

def pick (i : Fin 136) : Plan := deck.get ⟨i.val, i.isLt⟩
theorem allowed (i : Fin 136) : Valid (pick i) := checked _ (List.get_mem _ _)

theorem distinguish {i j : Fin 136} (h : pick i = pick j) : i = j := by
  apply Fin.ext
  exact List.nodup_iff_eq_of_getElem_eq.mp distinct _ _ i.isLt j.isLt h

abbrev Choices (q : Nat) := Fin q → Fin 136
def tailChoice {q : Nat} (x : Choices (q+1)) : Choices q := fun k => x k.succ

theorem series {b : Nat} {xs : List P} (h : Fits b (1,0) xs) (q : Nat) :
    ∃ F : Choices q → List P,
      (∀ u v, F u = F v → u = v) ∧
      (∀ u, Fits (b+12*q) (1,0) (F u) ∧ (F u).length = xs.length + 72*q) ∧
      (∀ u v, ((1,0) :: F u).Perm ((1,0) :: F v) ∧
        ((1,0) :: F u).getLast? = ((1,0) :: F v).getLast?) := by
  induction q with
  | zero =>
    refine ⟨fun _ => xs,fun u v _ => funext (fun i => Fin.elim0 i),?_,?_⟩
    · intro u; exact ⟨h,rfl⟩
    · intro u v; exact ⟨List.Perm.refl _,rfl⟩
  | succ q ih =>
    obtain ⟨F,inj,good,same⟩ := ih
    let G := fun u : Choices (q+1) => expand (pick (u 0)) (1,0) (F (tailChoice u))
    have step (u : Choices (q+1)) :=
      insert_plan (allowed (u 0)) (good (tailChoice u)).1
    refine ⟨G,?_,?_,?_⟩
    · intro u v e
      obtain ⟨eq,old⟩ := recover (allowed (u 0)) (allowed (v 0))
        (good (tailChoice u)).1 (good (tailChoice v)).1 e
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact distinguish eq
      · exact congrFun (inj _ _ old) j
    · intro u
      obtain ⟨hu,vu,_⟩ := step u
      refine ⟨?_,?_⟩
      · rw [Nat.mul_succ, ←Nat.add_assoc]; exact hu
      · unfold G
        rw [vu,(good _).2,Nat.mul_succ,Nat.add_assoc]
    · intro u v
      obtain ⟨perm,last⟩ := same (tailChoice u) (tailChoice v)
      refine ⟨(step u).2.2.2.trans (((perm.map embed).append_right strip).trans
        (step v).2.2.2.symm),?_⟩
      exact (last_expand (pick (u 0)) (1,0) _).trans
        ((congrArg (Option.map embed) last).trans
         (last_expand (pick (v 0)) (1,0) _).symm)

#print axioms series
end Weave

