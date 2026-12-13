import Subtail.FPSparseCheck

/-! Explore a finite labelled graph from a list of seeds. Materialize each
adjacency list on first use. The enumeration of nodes is only a proof bound. -/
namespace Subtail.FP.Recover
variable {N : Type} [EnumF N]
local instance : DecidableEq N := EnumF.decEq

abbrev Arcs (N : Type) := List (Bool × N)
abbrev Log (N : Type) := List (N × Arcs N)

def lookup (g : Log N) (v : N) :=
  (g.find? fun e => decide (e.1 = v)).map Prod.snd

theorem unseen (g : Log N) (v : N) :
    lookup g v = none ↔ v ∉ g.map Prod.fst := by
  simp [lookup,List.find?_eq_none,List.mem_map]
  constructor
  · exact fun h e he => h _ _ he rfl
  · rintro h a e he rfl
    exact h e he

variable (next : N → Arcs N)

def walk (g : Log N) (todo : List N) : Log N :=
  match todo with
  | [] => g
  | v::vs =>
    if _h : lookup g v = none then
      let es := next v
      walk ((v,es)::g) (es.map Prod.snd ++ vs)
    else walk g vs
termination_by (above (Sparse.seen (g.map Prod.fst)) EnumF.all, todo.length)
decreasing_by
  · apply Prod.Lex.left
    exact Sparse.shorter _ ((unseen _ _).mp _h)
  · exact Prod.Lex.right _ (Nat.lt_succ_self _)

def Generated (P : N → Prop) (g : Log N) :=
  ∀ e ∈ g, P e.1 ∧ e.2 = next e.1

theorem walk_sound (P : N → Prop)
    (step : ∀ v, P v → ∀ e ∈ next v, P e.2)
    (g : Log N) (todo : List N) (hg : Generated next P g) (ht : ∀ v ∈ todo, P v) :
    Generated next P (walk next g todo) := by
  induction g,todo using walk.induct next with
  | case1 g => rw [walk]; exact hg
  | case2 g v vs h es ih =>
    rw [walk,dif_pos h]
    have hv := ht v List.mem_cons_self
    apply ih
    · intro e he
      rcases List.mem_cons.mp he with rfl | m
      · exact ⟨hv,rfl⟩
      · exact hg _ m
    · intro u hu
      rcases List.mem_append.mp hu with m | m
      · obtain ⟨e,he,rfl⟩ := List.mem_map.mp m
        exact step v hv e he
      · exact ht u (List.mem_cons_of_mem _ m)
  | case3 g v vs h ih =>
    rw [walk,dif_neg h]
    exact ih hg fun u m => ht u (List.mem_cons_of_mem _ m)

theorem walk_closed (g : Log N) (todo : List N) :
    let keys := (walk next g todo).map Prod.fst
    (∀ v ∈ todo, v ∈ keys) ∧ (∀ v ∈ g.map Prod.fst, v ∈ keys) ∧
    ∀ v ∈ keys, v ∉ g.map Prod.fst → ∀ e ∈ next v, e.2 ∈ keys := by
  induction g,todo using walk.induct next with
  | case1 g =>
    rw [walk]
    exact ⟨by simp,fun _ h => h,fun _ h hn => False.elim (hn h)⟩
  | case2 g v vs h es ih =>
    rw [walk,dif_pos h]
    obtain ⟨tasks,old,fresh⟩ := ih
    refine ⟨?_,fun u m => old u (List.mem_cons_of_mem _ m),?_⟩
    · intro u hu
      rcases List.mem_cons.mp hu with rfl | m
      · exact old _ List.mem_cons_self
      · exact tasks u (List.mem_append_right _ m)
    · intro u hu hn e he
      by_cases eq : u = v
      · subst u
        exact tasks _ (List.mem_append_left _ (List.mem_map_of_mem he))
      · exact fresh _ hu (by simp [eq,hn]) _ he
  | case3 g v vs h ih =>
    rw [walk,dif_neg h]
    refine ⟨?_,ih.2⟩
    intro u hu
    rcases List.mem_cons.mp hu with rfl | m
    · exact ih.2.1 _ (Decidable.byContradiction fun hn => h ((unseen _ _).mpr hn))
    · exact ih.1 _ m

theorem read_generated {P : N → Prop} {g : Log N} (hg : Generated next P g)
    (v : N) (hv : v ∈ g.map Prod.fst) : lookup g v = some (next v) := by
  unfold lookup
  cases h : g.find? (fun e => decide (e.1 = v)) with
  | none => exact False.elim ((unseen g v).mp (by simp [lookup,h]) hv)
  | some e =>
    have hit := List.find?_some h
    have eq : e.1 = v := of_decide_eq_true hit
    exact congrArg some ((hg e (List.mem_of_find?_eq_some h)).2.trans (congrArg next eq))

/-- Only transitions out of reachable nodes need to agree. -/
theorem walk_congr (other : N → Arcs N) (P : N → Prop)
    (step : ∀ v, P v → ∀ e ∈ next v, P e.2)
    (same : ∀ v, P v → next v = other v)
    (g : Log N) (todo : List N) (ht : ∀ v ∈ todo, P v) :
    walk next g todo = walk other g todo := by
  induction g,todo using walk.induct next with
  | case1 g => rw [walk,walk]
  | case2 g v vs h es ih =>
    have hv := ht v List.mem_cons_self
    conv => rhs; rw [walk]
    rw [walk,dif_pos h,dif_pos h,← same v hv]
    apply ih
    intro u hu
    rcases List.mem_append.mp hu with m | m
    · obtain ⟨e,he,rfl⟩ := List.mem_map.mp m
      exact step v hv e he
    · exact ht u (List.mem_cons_of_mem _ m)
  | case3 g v vs h ih =>
    conv => rhs; rw [walk]
    rw [walk,dif_neg h,dif_neg h]
    exact ih fun u m => ht u (List.mem_cons_of_mem _ m)

end Subtail.FP.Recover
