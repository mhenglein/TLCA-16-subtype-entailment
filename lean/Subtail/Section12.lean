import Subtail.Section12Language
import Subtail.Section12Storage

/-!
Section 12 of the paper. The class transfers take exactly the indicated
literature hypotheses. No space bound on the existing decision procedure
is needed. The machine and encoding proofs have no literature hypotheses.
-/
namespace Subtail.Section12
open PaperTrees

/-- The order in Niehren–Priesnitz compares labels only on the common
domain, with bottom below product below top. -/
def Common (s t : Tree) : Prop :=
  ∀ w a b, s.node w a → t.node w b → TLCA16.Ordered a b

theorem common_iff (s t : Tree) : Common s t ↔ Below s t := by
  rw [PaperTrees.below_iff,TLCA16.below_iff]
  constructor
  · intro h w
    have x : Seen s w ((totalize s).label w) := Classical.choose_spec (seen_exists s w)
    have y : Seen t w ((totalize t).label w) := Classical.choose_spec (seen_exists t w)
    obtain ⟨u,hu,hs,eu⟩ := x
    obtain ⟨v,hv,ht,ev⟩ := y
    rcases List.prefix_or_prefix_of_prefix hu hv with ⟨suffix,e⟩ | ⟨suffix,e⟩
    · cases suffix with
      | nil => simp at e; subst v; exact h _ _ _ hs ht
      | cons c r =>
        subst v
        have lt := hv.length_le
        simp only [List.length_append,List.length_cons] at lt
        rcases h _ _ _ hs (ancestor t u c r ⟨_,ht⟩) with a | a | a
        · exact Or.inl a
        · cases a
        · have := congrArg List.length (eu a); omega
    · cases suffix with
      | nil => simp at e; subst u; exact h _ _ _ hs ht
      | cons c r =>
        subst u
        have lt := hu.length_le
        simp only [List.length_append,List.length_cons] at lt
        rcases h _ _ _ (ancestor s v c r ⟨_,hs⟩) ht with a | a | a
        · cases a
        · exact Or.inr (Or.inl a)
        · have := congrArg List.length (ev a.symm); omega
  · intro h w a b ha hb
    simpa [actual ha,actual hb] using h w

open Upper in
def commonAtom (σ : Name → Tree) : Atom → Prop
  | .eqn a b c => σ a = product (σ b) (σ c)
  | .le a b => Common (σ a) (σ b)

/-- NP99, restricted grammar, arbitrary trees. The emitted conjunction
is nonempty because it contains at least the full-product equation. -/
def np99 : Problem where
  Data := {x : Upper.Flat // x.constraints ≠ []}
  code x := Upper.restricted.code x.val
  yes x := ∀ σ, (∀ c ∈ x.val.constraints, commonAtom σ c) →
    Common (σ x.val.lhs) (σ x.val.rhs)

theorem np99_exact (x : np99.Data) :
    np99.yes x ↔ Upper.restricted.yes x.val := by
  have atom (σ : Upper.Name → Tree) (c : Upper.Atom) : commonAtom σ c ↔ Upper.holds σ c := by
    cases c <;> simp [commonAtom,Upper.holds,common_iff]
  simp only [np99,Upper.restricted,Upper.satisfies,atom,common_iff]

/-- Proposition 12.1 including rejection of malformed words. -/
theorem proposition_12_1 (hNP99 : PSpace np99) :
    PSpace (language (positives constantFree)) := by
  let f (u : Free) : np99.Data := ⟨Upper.translate u, by simp [Upper.translate]⟩
  apply Syntax.lift
  exact precompose (P := constantFree) (R := np99) f (scanner Upper.rules)
    (LinearPass.poly 9) Upper.reduction
    (fun u => (Upper.correct u).trans (np99_exact (f u)).symm) hNP99

/-- HR98 Section 4, binary CLOSED-UNIV. No silent transitions need
be assumed for hardness. The compiler itself supports them as well. -/
def hr98 : Problem where
  Data := {a : Lower.NFA // ∀ e ∈ a.edges, e.symbol ≠ none}
  code a := Lower.input a.val
  yes a := ∀ w, PaperAutomata.Reads a.val.edges a.val.initial w

theorem include_source (hHR98 : Hard hr98) : Hard Lower.closedUniv := by
  intro L h
  obtain ⟨m,c,p,hp,r⟩ := hHR98 L h
  refine ⟨m,c,p,hp,fun w => ?_⟩
  obtain ⟨a,h⟩ := r w
  exact ⟨a.val,h⟩

/-- Theorem 12.3 for the full languages, with no restriction on the query. -/
theorem theorem_12_3_full (hHR98 : Hard hr98) :
    Hard (language (Lower.entailment false)) ∧ Hard (language (Lower.entailment true)) :=
  ⟨Lower.general_hard (include_source hHR98) false,
   Lower.general_hard (include_source hHR98) true⟩

/-- Theorem 12.3. Both languages impose the depth-two, variable-query
and satisfiable-premise restrictions on the output. -/
theorem theorem_12_3 (hHR98 : Hard hr98) :
    Hard (language (positives (Lower.target false))) ∧
    Hard (language (positives (Lower.target true))) :=
  ⟨Lower.language_hard (include_source hHR98) false,
   Lower.language_hard (include_source hHR98) true⟩

end Subtail.Section12
