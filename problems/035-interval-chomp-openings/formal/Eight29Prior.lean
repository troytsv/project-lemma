import Eight29Solve
namespace Eight29
open Interval
set_option maxHeartbeats 550000
set_option maxRecDepth 1600

structure Ready (x:Nat) (B:Book) : Prop where
  sane : Sane B
  claim : ∀ P v, Fits x P v → (val B v 57 B.root ↔ free x ∧ Loss 29 8 off P)
  quiet : ∀ v, (∀ i,1≤i→i≤min 57 (414-x)→v i=true) → ¬val B v 57 B.root

variable {U:Nat→Book} {L:Sheet} {x:Nat}

theorem Ready.forbidden {B:Book} (s:Sane B) (z:B.root=0) (f:¬free x) : Ready x B where
  sane:=s
  claim:=by
    intro P v _
    rw [z]
    exact iff_of_false (s.zero _ _) (fun p=>f p.1)
  quiet:=by
    intro v _
    rw [z]; exact s.zero _ _

theorem Checked.back (c:Checked U x L) (old:∀ y,y<x→Ready y (U y)) :
    ∀ P v, Fits x P v → (val (U x) v 57 (digit L.R 2) ↔ before x 1 P) := by
  intro P v h
  let n := min x 57
  have hd := c.head
  simp only [header,Bool.and_eq_true,beq_iff_eq] at hd
  have eq:∀ j,j≤n → (val (U x) v 57 (digit L.R (4*j+2)) ↔
      ∃ y, y<x ∧ j<x-y ∧ goodAt 29 8 off P y) := by
    intro j hi
    induction i:n-j using Nat.strongRecOn generalizing j with
    | ind k ih =>
      by_cases s:j=n
      · rw [s,hd.1.1.1.2]
        refine iff_of_false (c.sane.zero _ _) ?_
        rintro ⟨y,l,t,py,loss⟩
        have dl:57<x-y := by unfold n at t;omega
        apply (old y l).quiet (project (x-y) v)
        · intro d _ u
          have b:d<x-y:=by omega
          simp [project,b]
        exact ((old y l).claim _ _ (h.earlier l)).mpr ⟨(h.keep _ py).1,loss⟩
      · have jn:j<n:=by omega
        have jlo:j+1≤x:=by unfold n at jn;omega
        have jhi:j+1≤57:=by unfold n at jn;omega
        have e:=below hd.2 (i:=j) jn
        simp only [rootCheck,Bool.and_eq_true] at e
        have forecast := old (x-(j+1)) (by omega)
        rw [c.orVal v (Nat.le_refl _) e.2,ih (n-(j+1)) (by omega) (j+1) jn rfl]
        rw [c.projection v forecast.sane (Nat.le_refl _) e.1]
        rw [←seek _ _ (j+1) (j+1) jhi (by
          intro a l u
          by_cases f:a<j+1
          · simp [project,f]
          · have a0:a=j+1:=by omega
            subst a; simp [project,gap])]
        have y0:x-(j+1)<x:=by omega
        have h1:=h.earlier y0
        rw [show x-(x-(j+1))=j+1 by omega] at h1
        rw [forecast.claim _ _ h1]
        constructor
        · rintro (⟨f,b⟩|⟨y,l,t,g⟩)
          · exact ⟨_,y0,by omega,h.low y0 f,b⟩
          · exact ⟨y,l,by omega,g⟩
        · rintro ⟨y,l,t,g⟩
          by_cases d:y=x-(j+1)
          · subst y
            exact .inl ⟨(h.keep _ g.1).1,g.2⟩
          · exact .inr ⟨y,l,by omega,g⟩
  have a:=eq 0 (by omega)
  rw [show 2=4*0+2 by decide,a]
  constructor
  · rintro ⟨y,l,_,p⟩
    exact ⟨y,by omega,p⟩
  · rintro ⟨y,l,p⟩
    have t:y<x:=by
      have h1:=(h.keep _ p.1).2
      unfold opt gap at h1;omega
    exact ⟨y,t,by omega,p⟩

theorem Checked.ready (c:Checked U x L) (hx:free x) (old:∀ y,y<x→Ready y (U y)) :
    Ready x (U x) := by
  have hd:=c.head
  simp only [header,Bool.and_eq_true,beq_iff_eq] at hd
  refine ⟨c.sane,?_,?_⟩
  · intro P v f
    have down:prior (U x) x 1 57 (digit L.R 2) P := fun A g fit _=>c.back old A g fit
    rw [and_iff_right hx]
    exact (c.game (n:=57) (by decide) hd.1.1.2 (mask.initial f) down f agrees.refl).symm
  · intro v h
    rw [seek _ _ 58 (min 57 (414-x)) (by omega) (by
       intro i l u
       rw [h _ l u]
       exact (decide_eq_true (by omega : i<58)).symm),hd.1.2]
    exact c.sane.zero _ _

end Eight29
