import Subtail.Section12Syntax
import Subtail.PaperAutomata

/-! Theorem 12.3. The postprocessor is a three-state sequential
transducer. No state identifier, list of edges or output buffer is stored. -/
namespace Subtail.Section12.Lower
open PaperAutomata ExpressionNormalization

variable {n : Nat}

/-- State variables begin with 1. Reserve the empty name for b and 0 for z. -/
def extend (d : Names n) : Names (n+2) where
  digits := Fin.cases [] (Fin.cases [false] (fun i => true :: d.digits i))
  distinct := by
    intro i j
    refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i <;>
      refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => ?_) j) j <;>
      simp only [Fin.cases_zero, Fin.cases_succ] <;> simp
    exact fun h => d.distinct h

structure NFA where
  n : Nat
  names : Names n
  edges : List (Edge n)
  initial : Fin n

def recordCode (d : Names n) (e : Edge n) : Tape :=
  ident (d.digits e.src) ++ [.mark e.symbol] ++ ident (d.digits e.dst) ++ [.done]

def input (a : NFA) : Tape :=
  [.header] ++ a.edges.flatMap (recordCode a.names) ++ [.initial] ++
    ident (a.names.digits a.initial) ++ [.ask]

def closedUniv : Problem where
  Data := NFA
  code := input
  yes a := ∀ w, Reads a.edges a.initial w

/-- The target promise includes depth, variable query and satisfiability.
The premises even admit a valuation by regular trees. -/
structure Shallow where
  n : Nat
  names : Names n
  G : Input n
  lhs : Fin n
  rhs : Fin n
  shallow : ∀ p ∈ G, depth p.1 ≤ 2 ∧ depth p.2 ≤ 2
  sat : ∃ ρ, ExprModels G ρ ∧ ∀ i, PaperModels.RegularTree (ρ i)

def target (regular : Bool) : Problem where
  Data := Shallow
  code y := formula y.names y.G (.var y.lhs) (.var y.rhs)
  yes y := if regular then PaperModels.RegularExprEntails y.G (.var y.lhs) (.var y.rhs)
           else ExprEntails y.G (.var y.lhs) (.var y.rhs)

def translate (a : NFA) : Shallow :=
  ⟨a.n+2, extend a.names, premises a.edges, x a.initial, b _, depth_two a.edges,
   regular_model a.edges⟩

theorem correct (a : NFA) (regular : Bool) :
    closedUniv.yes a ↔ (target regular).yes (translate a) := by
  cases regular
  · exact reduction a.edges a.initial
  · exact regular_reduction a.edges a.initial

def referenceCode : Tape :=
  ident [] ++ ident [] ++ [.prod,.bot,.prod] ++ ident [] ++ [.le]

def finishEdge : Option Bool → Tape
  | none => [.le]
  | some false => ident [false] ++ [.prod,.bot,.prod,.le]
  | some true => [.prod,.bot,.prod,.le]

/-- A mark opens the right side of an edge inequality. For a 1-edge the
spare name precedes the destination. For a 0-edge it follows it. -/
def streamStep (m : Option Bool) : Sym → Option Bool × Tape
  | .header => (none,referenceCode)
  | .initial => (none,[])
  | .start => (m,[.start,.bit true])
  | .mark o => (o,if o = some true then ident [false] else [])
  | .done => (none,finishEdge m)
  | .ask => (none,ident [] ++ [.ask])
  | a => (m,[a])

abbrev filter : Filter where
  Q := Option Bool
  finite := by
    refine ⟨[none,some false,some true],fun a => ?_⟩
    match a with | none | some false | some true => simp
  start := none
  step := streamStep

theorem feed_bits (m : Option Bool) (bs : List Bool) :
    filter.feed m (bs.map Sym.bit) = (m,bs.map Sym.bit) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [List.map_cons, Filter.feed, show filter.step m (.bit b) = (m,[.bit b]) from rfl]
    simp [ih]

theorem feed_ident (m : Option Bool) (bs : List Bool) :
    filter.feed m (ident bs) = (m,ident (true :: bs)) := by
  unfold ident
  rw [Filter.feed_append,Filter.feed_append,feed_bits]
  simp [filter, Filter.feed,streamStep]

theorem feed_record (d : Names n) (e : Edge n) :
    filter.feed none (recordCode d e) = (none,pair (extend d) .le (edge e)) := by
  unfold recordCode
  rw [Filter.feed_append, Filter.feed_append, Filter.feed_append,feed_ident,feed_ident]
  obtain ⟨i,j,o⟩ := e
  match o with
  | none | some false | some true =>
    simp [filter, Filter.feed,streamStep,finishEdge,edge,pair,term,extend,x,z,context,ident] <;> rfl

theorem feed_records (d : Names n) (A : List (Edge n)) :
    filter.feed none (A.flatMap (recordCode d)) =
      (none,(A.map edge).flatMap (pair (extend d) .le)) := by
  induction A with
  | nil => rfl
  | cons e es ih =>
    rw [List.flatMap_cons, Filter.feed_append, feed_record]
    simp [ih]

theorem feed_input (a : NFA) (r : Bool) :
    (filter.feed filter.start (input a)).2 = (target r).code (translate a) := by
  unfold input
  rw [Filter.feed_append,Filter.feed_append,Filter.feed_append,Filter.feed_append]
  have header : filter.feed filter.start [.header] = (none,referenceCode) := rfl
  rw [header]
  simp only [feed_records, feed_ident]
  simp [target,translate,formula,premises,pair,term,b,extend,x,filter,Filter.feed,
    streamStep,referenceCode,context,ident]

/-- Linear output on every tape, including incomplete records. -/
theorem length_bound (q : filter.Q) (w : Tape) :
    (filter.feed q w).2.length ≤ 10 * w.length := by
  induction w generalizing q with
  | nil => simp [Filter.feed]
  | cons t w ih =>
    have lim : (filter.step q t).2.length ≤ 10 := by
      change (streamStep q t).2.length ≤ 10
      change Option Bool at q
      match q, t with
      | _, .mark none | _, .mark (some true) | _, .mark (some false)
      | none, .done | some true, .done | some false, .done => simp [streamStep,finishEdge,ident]
      | _, .header | _, .initial | _, .start | _, .ask | _, .stop | _, .le
      | _, .bot | _, .prod | _, .eqn | _, .delim | _, .bit _ => simp [streamStep,referenceCode,ident]
    simp only [Filter.feed,List.length_append,List.length_cons]
    rw [Nat.mul_succ, Nat.add_comm (10 * w.length)]
    exact Nat.add_le_add lim (ih _)

/-- Deterministic logspace hardness, with just the CLOSED-UNIV source
result as a hypothesis. The same machine works in both domains. -/
theorem hardness (hHR : Hard closedUniv) : Hard (target false) ∧ Hard (target true) := by
  have both (r : Bool) : Hard (target r) :=
    Filter.transfer (P := closedUniv) (R := target r) filter translate
      10 (length_bound _) (fun a => feed_input a r) (fun a => correct a r) hHR
  exact ⟨both false,both true⟩

end Subtail.Section12.Lower
