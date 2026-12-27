module

public import Lemma034.TwinReply

@[expose] public section

namespace Chomp.Chain.Arena
open Coin Numbers Box Series

variable {K : Arena} {A W : Pool} {h k d i : Nat} {s u t : Bool}

/-- A is the set of unused ordinary coins. At a spent endpoint the two
checkers of a given challenge may also both have been removed. -/
structure Plain (K : Arena) (W A : Pool) (d : Nat) : Prop where
  bit : d≤1
  shown : ∀ i,i<K.n → (K.live W (play i) ↔ A i)
  set : ∀ i,i<K.n → A i → K.up W (play i)
  ready : ∀ h,h<2*K.m → K.live W (ask h)
  lit : ∀ h,h<2*K.m → (K.up W (ask h) ↔ h%2=d)
  together : ∀ h,h<2*K.m → ∀ s b c,
    K.live W (check h s b) → K.live W (check h s c)
  intact : ∀ h,h<2*K.m → ∀ s,A (K.endAt h s) → ∀ b,K.live W (check h s b)
  status : ∀ h,h<2*K.m → ∀ s b,K.live W (check h s b) →
    (K.up W (check h s b) ↔ b=false ∧ ¬A (K.endAt h s))

theorem plain (K : Arena) : K.Plain K.game.allVars (fun i => i<K.n) 0 where
  bit := by decide
  shown i h := iff_of_true (bounded (K:=K) (a:=play i) h) h
  set i h _ := (heads (K:=K) (a:=play i) h).mpr trivial
  ready h p := bounded (K:=K) (a:=ask h) p
  lit h p := heads (K:=K) (a:=ask h) p
  together h e s _ c _ := bounded (K:=K) (a:=check h s c) e
  intact h e s _ b := bounded (K:=K) (a:=check h s b) e
  status h e s b _ := by
    rw [heads (K:=K) (a:=check h s b) e]
    exact iff_of_false id (fun r => r.2 (endOk e s))

theorem Plain.ordinary (q : K.Plain W A d) (v : i<K.n) (a : A i) :
    K.Plain (K.after W (play i)) (drop A i) (1-d) := by
  have l := (q.shown i v).mpr a
  have u : K.valid (play i) := v
  have b := q.bit
  refine ⟨by omega,?_,?_,?_,?_,?_,?_,?_⟩
  · intro j g
    rw [still (K:=K) (a:=play j) g u,q.shown j g]
    simp only [drop,ne_eq,play.injEq]
  · rintro j g ⟨w,e⟩
    exact (sameFace (K:=K) (a:=play j) g u (by simp [e]) l id).mpr (q.set j g w)
  · intro h z
    exact (still (a:=ask h) z u W).mpr ⟨q.ready h z,by simp⟩
  · intro h z
    rw [switched (a:=ask h) z u (by simp) l trivial,q.lit h z]
    omega
  · intro h z s w c g
    exact (still (a:=check h s c) z u W).mpr ⟨q.together h z s w c g.1,by simp⟩
  · intro h z s g t
    exact (still (a:=check h s t) z u W).mpr ⟨q.intact h z s g.1 t,by simp⟩
  · intro h z s t g
    rw [face (a:=check h s t) z u (by simp) l, q.status h z s t g.1]
    change ((_ ∧ ¬_) ↔ ¬(t=false ∧ i=K.endAt h s)) ↔ _
    by_cases r : i=K.endAt h s
    · subst i; cases t <;> simp [drop,a]
    · cases t <;> simp [drop,r,Ne.symm r]

theorem Plain.twin (q : K.Plain W A d) (p : h<2*K.m)
    (w : K.live W (check h s u)) (l : K.up W (check h s u)) :
    K.Twins W h s := by
  have a := ((q.status h p s u w).mp l).2
  have r := q.together h p s u
  refine ⟨p,fun e => a ((q.shown _ (endOk p s)).mp e),fun t => r t w,?_⟩
  rw [q.status h p s false (r false w),q.status h p s true (r true w)]
  simp [a]

theorem Plain.resume (q : K.Plain W A d) (p : h<2*K.m)
    (w : K.live W (check h s u)) (l : K.up W (check h s u)) :
    K.Plain (K.clear W h s u) A d := by
  have g := q.twin p w l
  have a := ((q.status h p s u w).mp l).2
  have r (j : Nat) (v : j<K.n) :
      K.live (K.clear W h s u) (play j) ↔ A j := by
    rw [stays g (a:=play j) v u,q.shown j v]
    simp
  have t (j : Nat) (b : j<2*K.m) :
      K.live (K.clear W h s u) (ask j) :=
    (stays g (a:=ask j) b u).mpr ⟨q.ready j b,by simp⟩
  refine ⟨q.bit,r,?_,t,?_,?_,?_,?_⟩
  · intro i v x
    exact (repeats g (a:=play i) v l ((r i v).mpr x)).mpr (q.set i v x)
  · intro j b
    rw [repeats g (a:=ask j) b l (t j b),q.lit j b]
  · intro j b z c e x
    obtain ⟨v,n⟩ := (stays g (a:=check j z c) b u).mp x
    refine (stays g (a:=check j z e) b u).mpr ⟨q.together j b z c e v,?_⟩
    intro y k
    cases k
    exact n _ rfl
  · intro j b z f c
    refine (stays g (a:=check j z c) b u).mpr ⟨q.intact j b z f c,?_⟩
    intro y k
    cases k
    exact a f
  · intro j b z c x
    rw [repeats g (a:=check j z c) b l x,q.status j b z c x.1.1]

end Chomp.Chain.Arena
