import WBayPredict
namespace Current.Wide.Bay
open Interval Pins
noncomputable section
variable {a p n g i j k h t r u v x y z b m e : Nat} {P Q : Pos} {l : List Ink}

open Lens
abbrev Flow := Pos → Script
def glue (f g : Flow) : Flow := fun P=>f P ++ g P

def Bundle (p : Page) (b : Lens.Table) (z : Gate) (v : Nat) (m : List Ink) (c : Flow) :=
  ∃ w, Wired p w ∧ (∀ P, Tracks Fan.A73 P b w (c P)) ∧ Bounds z w ∧ Printed w m ∧
      ∀ P, (∀ i∈m, matchAt P i) → accepts w v P

def Route (p : Page) (b : Lens.Table) (z : Gate) (v : Nat) (m : List Ink) (c : Flow)
    (p' : Page) (b' : Lens.Table) (z' : Gate) (v' : Nat) :=
  ∀ m' c', Bundle p' b' z' v' m' c' → Bundle p b z v (m++m') (glue c c')

variable {p₀ p₁ p₂ : Page} {b₀ b₁ b₂ : Lens.Table} {z₀ z₁ z₂ : Gate} {v₀ v₁ v₂ : Nat}
         {c₀ c₁ : Flow} {m₀ m₁ : List Ink} {d : Role} {u₀ : Action} {b₃ : Bool}

theorem Route.glueWith (f : Route p₀ b₀ z₀ v₀ m₀ c₀ p₁ b₁ z₁ v₁)
    (g : Route p₁ b₁ z₁ v₁ m₁ c₁ p₂ b₂ z₂ v₂) :
    Route p₀ b₀ z₀ v₀ (m₀++m₁) (glue c₀ c₁) p₂ b₂ z₂ v₂ := by
  intro v w h
  rw [List.append_assoc,
    show glue (glue c₀ c₁) w=glue c₀ (glue c₁ w) by funext;simp [glue]]
  exact f _ _ (g _ _ h)

theorem Route.done (f : Route p₀ b₀ z₀ v₀ m₀ c₀ p₁ b₁ z₁ 1)
    (p : final p₁=true) (b : closing b₁ Fan.A73=true) (z : finishGate z₁=true) :
    Bundle p₀ b₀ z₀ v₀ m₀ c₀ := by
  have h : Bundle p₁ b₁ z₁ 1 [] (fun _=>[]) :=
    ⟨[],.stop p,fun _=>.stop b,.stop z,.nil,by intros;rfl⟩
  simpa only [List.append_nil,show glue c₀ (fun _=>[])=c₀ by funext;simp [glue]] using f _ _ h

theorem fixed : Route p₀ b₀ z₀ v₀ [] (fun _=>[]) p₀ b₀ z₀ v₀ := fun _ _ h=>h

theorem pitch (e : Edge t d p₀ p₁ p₁) (h : Link u₀ t d b₀ b₁ b₁)
    (q : Span t d z₀ z₁ z₁ 0 z₀.n) (s : d.site=true) (x : Nat)
    (j : hop t b₃ v₀=v₁) (m : Route p₁ b₁ z₁ v₁ m₀ c₀ p₂ b₂ z₂ v₂) :
    Route p₀ b₀ z₀ v₀ (⟨d,x,b₃⟩::m₀) (fun P=> offer u₀ (Fan.present P x) (c₀ P)) p₂ b₂ z₂ v₂ := by
  intro r k b
  obtain ⟨w,y,c,z,u,f⟩ := m r k b
  refine ⟨⟨t,d,x⟩::w,.more e (by intro b _;cases b <;> exact y),?_,
    .next e.stable q (by intro b _;cases b <;>exact z),.bit (i:=⟨d,x,b₃⟩) s u,?_⟩
  · intro P
    have eq : glue (fun P=> offer u₀ (Fan.present P x) (c₀ P)) k P =
        offer u₀ (feed P ⟨t,d,x⟩) (glue c₀ k P) := by
      rw [bitEq (u:=⟨t,d,x⟩) s]; cases u₀ <;>rfl
    rw [eq]
    exact .next h (by rw [ite_self];exact c P)
  intro P g
  have y := g ⟨d,x,b₃⟩ (by simp)
  have v : feed P ⟨t,d,x⟩=b₃ := by rw [bitEq (u:=⟨t,d,x⟩) s];exact y
  rw [accepts,run,v,j]
  exact f P (fun i e=>g i (List.mem_cons.mpr (.inr e)))

theorem forkRoute (e : Edge t branch p₀ p₁ p₂) (h : Link u₀ t branch b₀ b₁ b₂)
    (q : Span t branch z₀ z₁ z₂ 0 z₀.n) (b : Bool) (j : hop t b v₀=v₁)
    {p₃ : Page} {m₃ : Lens.Table} {z₃ : Gate}
    (m : Route (if b then p₂ else p₁) (if b then b₂ else b₁)
          (if b then z₂ else z₁) v₁ m₀ c₀ p₃ m₃ z₃ v₂) :
    Route p₀ b₀ z₀ v₀ m₀ (fun P=> offer u₀ b (c₀ P)) p₃ m₃ z₃ v₂ := by
  intro r k g
  obtain ⟨w,y,c,z,u,f⟩ := m r k g
  refine ⟨⟨t,branch,b.toNat⟩::w,.more e ?_,?_,.next e.stable q ?_,.skip u,?_⟩
  · intro d l
    have a : d=b := by rw [l rfl];cases b <;>rfl
    rw [a];exact y
  · intro P
    have eq : glue (fun P=> offer u₀ b (c₀ P)) k P =
        offer u₀ (feed P ⟨t,branch,b.toNat⟩) (glue c₀ k P) := by
      cases b <;>cases u₀ <;>rfl
    rw [eq]
    apply Tracks.next h
    have a : feed P ⟨t,branch,b.toNat⟩=b := by cases b <;> rfl
    rw [a];exact c P
  · intro d l
    have a : d=b := by rw [l rfl];cases b <;>rfl
    rw [a];exact z
  intro P a
  have g : feed P ⟨t,branch,b.toNat⟩=b := by cases b <;> rfl
  rw [accepts,run,g,j]
  exact f P a

end
end Current.Wide.Bay

