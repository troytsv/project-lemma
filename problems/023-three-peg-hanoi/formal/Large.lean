import Projection
import RegionProof
import Routes

namespace EC5
variable {n : Nat}

theorem projection_reached (hn : 5 < n) {s : State n} (r : Reach true s)
    (h : aligned s.pos) : Arrived (project hn (view s)) := by
  induction r with
  | initial => exact ⟨opening 5,.initial,rfl⟩
  | @play t a rt l ih =>
    by_cases ht : aligned t.pos
    · obtain ⟨s5,r5,eq⟩ := ih ht
      obtain ⟨b,m,rfl⟩ := (physical_project hn rt ht a).mp l
      have l5 := (exact_moves r5.coherent true b).mp (by rwa [eq])
      exact ⟨step s5 b,.play r5 l5,by rw [step_view,step_view,eq,project_after]⟩
    · obtain ⟨x,y,z,xy,xz,yz,e⟩ := return_key hn rt ht l h
      rw [e]
      exact Sample.reachable x y z xy xz yz

def guarded (hn : 5 < n) (b : Bool) (s : State n) : Prop :=
  Reach true s ∧ (aligned s.pos → Cert.table.region b (project hn (view s)))

theorem away (hn : 5 < n) {s : State n} {a : Move n} (r : Reach true s)
    (h : ¬aligned s.pos) (l : legal true s a) (b : Bool) : guarded hn b (step s a) := by
  refine ⟨.play r l,?_⟩
  intro ret
  obtain ⟨x,y,z,xy,xz,yz,u⟩ := return_key hn r h l ret
  rw [u]
  exact Cert.atReturn x y z xy xz yz b

theorem large_guard (hn : 5 < n) : Guards true (guarded hn) := by
  constructor
  · rintro s ⟨r,g⟩
    by_cases h : aligned s.pos
    · obtain ⟨a,m,p⟩ := Cert.closed.1 _ (g h)
      have l := (physical_project hn r h (up hn a)).mpr ⟨a,m,rfl⟩
      exact ⟨_,l,.play r l,fun _ => by rwa [step_view,project_after]⟩
    · obtain ⟨a,l⟩ := (separated_live (by omega : 0 < n) h).2
      exact ⟨a,l,away hn r h l false⟩
  · rintro s ⟨r,g⟩
    by_cases h : aligned s.pos
    · rcases Cert.closed.2 _ (g h) with t|⟨⟨a,m⟩,u⟩
      · exact Or.inl ((stopping s).mp ((stop_eq hn (v:=view s) h).mpr t))
      · refine Or.inr ⟨⟨_,(physical_project hn r h (up hn a)).mpr ⟨a,m,rfl⟩⟩,?_⟩
        intro c l
        obtain ⟨b,k,rfl⟩ := (physical_project hn r h c).mp l
        refine ⟨.play r l,fun _ => ?_⟩
        rw [step_view,project_after]
        exact u b k
    · exact Or.inr ⟨(separated_live (by omega : 0 < n) h).2, fun _ l => away hn r h l true⟩

theorem draw_large (hn : 5 ≤ n) : Draw true (opening n) := by
  by_cases h : n = 5
  · subst n
    exact Cert.five
  have gt : 5 < n := by omega
  have safe (b : Bool) : Safe true b (opening n) :=
    ⟨guarded gt,large_guard gt,.initial,fun _ => Cert.atStart b⟩
  exact ⟨safe true,safe false⟩

end EC5
