import Subtail.FiniteTreeDecision
import Subtail.RegularCountermodelProducer

/-!
# Formal paper bridges for finite and regular trees

These declarations expose the §13 finite-tree results and Proposition 12.2
using the existing checked decision and producer modules. The regular model
is a finite graph unfolding and can therefore denote an infinite tree.
-/
namespace Subtail.PaperModels

open TreeSemantics ExpressionNormalization CanonicalModel CanonicalReachability
  StackSummary StackReachability FiniteTreeReduction FiniteTreeDecision
  RegularTreeCertificate

/-- A finite list enumerates the product addresses. No computable test
for the input predicate is assumed. -/
theorem finite_iff_listed (X : Tree) :
    FiniteTree X ↔ ∃ L : List Word, ∀ w, X.nodes w ↔ w ∈ L := by
  classical
  constructor
  · rintro ⟨N,hN⟩
    let all := (List.range N).flatMap RegularCountermodelProducer.wordsOfLength
    refine ⟨all.filter (fun w => decide (X.nodes w)), fun w => ?_⟩
    rw [List.mem_filter,decide_eq_true_eq]
    exact ⟨fun h => ⟨List.mem_flatMap.mpr ⟨w.length,List.mem_range.mpr (hN w h),
      RegularCountermodelProducer.word_enumerated w⟩,h⟩,And.right⟩
  · rintro ⟨L,hL⟩
    have bound (xs : List Word) : ∃ N, ∀ w ∈ xs, w.length < N := by
      induction xs with
      | nil => exact ⟨0, by simp⟩
      | cons u xs ih =>
        obtain ⟨m,hm⟩ := ih
        refine ⟨m + u.length + 1, fun w hw => ?_⟩
        rcases List.mem_cons.mp hw with rfl | h
        · omega
        · have := hm w h
          omega
    obtain ⟨N,h⟩ := bound L
    exact ⟨N,fun w hw => h w ((hL w).mp hw)⟩

abbrev Growth (C : List (Constraint n)) : Prop :=
  growthCheck (systemOf C) = true

abbrev NoGrowth (C : List (Constraint n)) : Prop :=
  growthCheck (systemOf C) = false

/-! §13.1: the explicit `n` bound, rather than only existence of some bound. -/

theorem acyclic_word_bound (C : List (Constraint n)) (hg : NoGrowth C)
    {q m : Fin n} {w : Word} (hw : Pop (reverse (systemOf C)) q w m) :
    w.length < n := by
  exact PopAcyclic.pop_length_lt_of_no_nonempty_loop (reverse (systemOf C))
    (growthCheck_false_no_loop (systemOf C) hg) hw

/-! The depth estimate used by the finite canonical replacement. -/

theorem depth_bound
    (C : List (Constraint n)) (seeds : List (Fin n × Word)) (d : Nat)
    (hg : NoGrowth C)
    (hseed : ∀ p u, (p, u) ∈ seeds → u.length ≤ d)
    {q : Fin n} {w : Word}
    (hr : Reachable (systemOf C) seeds q w) :
    w.length < n + d := by
  obtain ⟨p, u, hpu, hpath⟩ := hr
  obtain ⟨x, y, z, m, hux, hwz, _, hq⟩ := reaches_normal hpath
  change u = x ++ z at hux
  change w = y ++ z at hwz
  have hy : y.length < n := acyclic_word_bound C hg hq
  have hu : u.length ≤ d := hseed p u hpu
  have hzle : z.length ≤ u.length := by
    rw [hux]
    simp
  rw [hwz]
  simp only [List.length_append]
  omega

/-! §13.3: normalized finite-tree entailment transfer. -/

theorem finite_entails_iff_growth_or_entails
    (C : List (Constraint n)) (a b : Fin n) :
    FiniteEntails C a b ↔ Growth C ∨ Entails C a b := by
  constructor
  · intro hf
    by_cases hg : Growth C
    · exact Or.inl hg
    · right
      have hfalse : NoGrowth C := by
        cases hcheck : growthCheck (systemOf C) with
        | false => exact hcheck
        | true => exact False.elim (hg hcheck)
      exact (finiteEntails_iff_entails_of_uniform_reverse_pop C a b
        (growthCheck_false_bound (systemOf C) hfalse)).mp hf
  · rintro (hg | he)
    · intro rho hfinite hm
      exact False.elim (growthCheck_true_noFiniteModel C hg
        ⟨rho, hm, hfinite⟩)
    · intro rho _ hm
      exact he rho hm

/-! §13.4: finite satisfiability transfer in both directions. -/

theorem finite_satisfiable_iff_satisfiable_and_no_growth
    (C : List (Constraint n)) :
    FiniteSatisfiable C ↔ Satisfiable C ∧ NoGrowth C := by
  constructor
  · rintro ⟨rho, hm, hfinite⟩
    refine ⟨⟨rho, hm⟩, ?_⟩
    cases hg : growthCheck (systemOf C) with
    | false => exact hg
    | true =>
        exact False.elim (growthCheck_true_noFiniteModel C hg
          ⟨rho, hm, hfinite⟩)
  · rintro ⟨hsat, hg⟩
    have hderived : DerivedBounded C (forcedSeeds C) := by
      rw [← forcedList_pred, derivedBounded_iff_noHot]
      rintro m ⟨_,hot⟩
      exact hot ⟨n, fun q w hp => acyclic_word_bound C hg hp⟩
    have hc := forcedSeeds_closed C
    have hr := forcedSeeds_roots C
    exact ⟨closureValuation C (forcedSeeds C) hc hr,
      closure_models hc hr ((satisfiable_iff_forced_safe C).mp hsat),
      (closureFinite_iff_derivedBounded C (forcedSeeds C) hc hr).mpr hderived⟩

def finiteSatCheck (C : List (Constraint n)) : Bool :=
  satCheck C && !growthCheck (systemOf C)

theorem finiteSatCheck_correct (C : List (Constraint n)) :
    finiteSatCheck C = true ↔ FiniteSatisfiable C := by
  rw [finite_satisfiable_iff_satisfiable_and_no_growth]
  simp [finiteSatCheck,NoGrowth]

/-! Proposition 12.2: finite graph countermodels and the regular restriction. -/

def RegularTree (X : Tree) : Prop :=
  ∃ v : Nat, ∃ G : RegularTreeCertificate.Graph v, ∃ i : Fin v,
    X = RegularTreeCertificate.treeOf G i

def RegularExprEntails (G : Input n) (s t : Expr n) : Prop :=
  ∀ rho, (∀ q, RegularTree (rho q)) → ExprModels G rho →
    Below (eval rho s) (eval rho t)

theorem model_valuation_regular (m : RegularCountermodelProducer.Model n)
    (q : Fin n) : RegularTree (m.valuation q) := by
  exact ⟨m.size, m.graph, m.roots q, rfl⟩

theorem regular_countermodel
    (G : Input n) (s t : Expr n) (h : ¬ ExprEntails G s t) :
    ∃ m, RegularCountermodelProducer.produce G s t = some m ∧
      ExprModels G m.valuation ∧
      (eval m.valuation s).nodes m.word ∧
      ¬ (eval m.valuation t).nodes m.word ∧
      ∀ q, RegularTree (m.valuation q) := by
  obtain ⟨m, hm⟩ := RegularCountermodelProducer.produce_complete G s t h
  have hs := RegularCountermodelProducer.produce_sound G s t m hm
  exact ⟨m, hm, hs.1, hs.2.1, hs.2.2,
    fun q => model_valuation_regular m q⟩

theorem entails_iff_regular_entails
    (G : Input n) (s t : Expr n) :
    ExprEntails G s t ↔ RegularExprEntails G s t := by
  classical
  constructor
  · intro h rho _ hm
    exact h rho hm
  · intro hr rho hm
    apply Classical.byContradiction
    intro hbelow
    have hnot : ¬ ExprEntails G s t := by
      intro he
      exact hbelow (he rho hm)
    obtain ⟨m, _, hmodel, hleft, hright, hregular⟩ :=
      regular_countermodel G s t hnot
    exact hright ((hr m.valuation hregular hmodel) m.word hleft)

end Subtail.PaperModels
