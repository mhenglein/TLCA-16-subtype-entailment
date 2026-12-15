import Std

/-!
Deterministic space on words over one fixed finite alphabet. Control,
input symbol and the two observed stack symbols index a finite table.
No instruction can inspect an unbounded word or a Lean object as a key.
-/
namespace Subtail.Section12

inductive Sym where
  | bit (b : Bool)
  | start | stop | bot | prod | le | ask
  | delim | eqn
  | header | initial | mark (label : Option Bool) | done
  deriving DecidableEq, Repr

abbrev Tape := List Sym
abbrev Store := List Tape

def charge : Store → Nat
  | [] => 0
  | w :: ws => w.length + 1 + charge ws

def first (s : Store) := s.headD []
def second (s : Store) := s.tail.headD []

/-- One delimiter is charged even for an empty word. -/
theorem top_cost (s : Store) : (first s).length + (second s).length ≤ charge s := by
  match s with
  | [] | [_] | _ :: _ :: _ => simp [charge, first, second] <;> omega

inductive Piece where
  | lit (xs : Tape)
  | a | b | tailA | tailB
  deriving Repr

abbrev Template := List Piece

def expand (s : Store) : Piece → Tape
  | .lit w => w
  | .a => first s
  | .b => second s
  | .tailA => (first s).tail
  | .tailB => (second s).tail

def fill (s : Store) (w : Template) := w.flatMap (expand s)

structure Edit where
  drop : Nat
  push : List Template

def edit (d : Edit) (s : Store) :=
  d.push.map (fill s) ++ s.drop d.drop

inductive Move where | left | stay | right

structure Head where
  left : Tape
  right : Tape

def move : Move → Head → Head
  | .stay, h => h
  | .right, ⟨l, a :: r⟩ => ⟨a :: l, r⟩
  | .left, ⟨a :: l, r⟩ => ⟨l, a :: r⟩
  | _, h => h

/-- End of input, end of stack and an empty stack word are distinguishable. -/
structure View where
  atStart : Bool
  symbol : Option Sym
  a : Option (Option Sym)
  b : Option (Option Sym)
  more : Bool
  deriving DecidableEq

def view (h : Head) (s : Store) : View :=
  ⟨h.left.isEmpty, h.right.head?, s.head?.map List.head?, s.tail.head?.map List.head?,
    !(s.drop 2).isEmpty⟩

structure Instruction (Q E : Type) where
  next : Q
  dir : Move
  update : Edit
  emit : E

structure Machine (E : Type) where
  Q : Type
  finite : ∃ qs : List Q, ∀ q, q ∈ qs
  start : Q
  step : Q → View → Option (Instruction Q E)

/-- A terminating computation with a cap on every work store.
Output is write-only. A logarithmic-space machine emits literals only.
A materialized stage can also copy the top words, paying for its output. -/
inductive Run {E : Type} (M : Machine E) (emit : Store → E → Tape) (cap : Nat) :
    M.Q → Head → Store → Tape → Prop
  | halt {q h s} (space : charge s ≤ cap) (last : M.step q (view h s) = none) :
      Run M emit cap q h s []
  | next {q h s out} (space : charge s ≤ cap) (i : Instruction M.Q E)
      (step : M.step q (view h s) = some i)
      (rest : Run M emit cap i.next (move i.dir h) (edit i.update s) out) :
      Run M emit cap q h s (emit s i.emit ++ out)

namespace Run
variable {E : Type} {M : Machine E} {emit : Store → E → Tape}
  {k : Nat} {q : M.Q} {h : Head} {s : Store} {x y : Tape}

theorem mono (r : Run M emit k q h s x) {k' : Nat} (le : k ≤ k') :
    Run M emit k' q h s x := by
  induction r with
  | halt a b => exact .halt (Nat.le_trans a le) b
  | next a i b _ ih => exact .next (Nat.le_trans a le) i b ih

theorem unique (r : Run M emit k q h s x) {k' : Nat}
    (r' : Run M emit k' q h s y) : x = y := by
  induction r generalizing y with
  | halt _ last =>
    cases r' with
    | halt => rfl
    | next _ _ st => simp [last] at st
  | next _ i st _ ih =>
    cases r' with
    | halt _ last => simp [last] at st
    | next _ j st' rest =>
      cases Option.some.inj (st.symm.trans st')
      rw [ih rest]
end Run

/-- Fixed finite pipelines. Output of each stage is materialized and charged
before it becomes the next read-only input. -/
inductive Program where
  | stage (m : Machine Template)
  | seq (p q : Program)

inductive Exec (k : Nat) : Program → Tape → Tape → Prop
  | stage {x y} (m : Machine Template) (input : x.length ≤ k) (output : y.length ≤ k)
      (run : Run m fill k m.start ⟨[],x⟩ [] y) : Exec k (.stage m) x y
  | seq {p q x y z} (one : Exec k p x y) (two : Exec k q y z) :
      Exec k (.seq p q) x z

theorem Exec.mono {k k' p x y} (r : Exec k p x y) (h : k ≤ k') :
    Exec k' p x y := by
  induction r with
  | stage m i o r => exact .stage m (Nat.le_trans i h) (Nat.le_trans o h) (r.mono h)
  | seq _ _ i j => exact .seq i j

theorem Exec.unique {k p x y} (r : Exec k p x y) {k' z} (r' : Exec k' p x z) :
    y = z := by
  induction r generalizing z with
  | stage _ _ _ r =>
    cases r' with | stage _ _ _ r' => exact r.unique r'
  | seq _ _ i j =>
    cases r' with
    | seq u v =>
      cases i u
      exact j v

inductive Poly : (Nat → Nat) → Prop
  | const (c : Nat) : Poly (fun _ => c)
  | id : Poly (fun x => x)
  | add {p q} : Poly p → Poly q → Poly (fun x => p x + q x)
  | mul {p q} : Poly p → Poly q → Poly (fun x => p x * q x)

theorem Poly.mono {p} (hp : Poly p) {x y : Nat} (h : x ≤ y) : p x ≤ p y := by
  induction hp with
  | const => exact Nat.le_refl _
  | id => exact h
  | add _ _ i j => exact Nat.add_le_add i j
  | mul _ _ i j => exact Nat.mul_le_mul i j

theorem Poly.comp {p q} (hp : Poly p) (hq : Poly q) : Poly (fun x => p (q x)) := by
  induction hp with
  | const c => exact .const c
  | id => exact hq
  | add _ _ i j => exact .add i j
  | mul _ _ i j => exact .mul i j

/-- Problems use well-formed representations. Complexity is measured on
the complete code. A decider must handle every legal presentation. -/
structure Problem where
  Data : Type
  code : Data → Tape
  yes : Data → Prop

def PSpace (P : Problem) : Prop :=
  ∃ m f, Poly f ∧ ∀ a : P.Data, ∃ b : Bool,
    Exec (f (P.code a).length) m (P.code a) [.bit b] ∧ (b = true ↔ P.yes a)

theorem precompose {P R : Problem} (map : P.Data → R.Data) (m : Machine Template)
    {f} (hf : Poly f)
    (run : ∀ a, Exec (f (P.code a).length) (.stage m) (P.code a) (R.code (map a)))
    (correct : ∀ a, P.yes a ↔ R.yes (map a)) (hR : PSpace R) : PSpace P := by
  obtain ⟨d,g,hg,hd⟩ := hR
  refine ⟨.seq (.stage m) d, _, hf.add (hg.comp hf), fun a => ?_⟩
  have firstRun := run a
  have size : (R.code (map a)).length ≤ f (P.code a).length := by
    cases firstRun with | stage _ _ h _ => exact h
  obtain ⟨b,r,t⟩ := hd (map a)
  exact ⟨b, .seq (firstRun.mono (Nat.le_add_right _ _))
    (r.mono (Nat.le_trans (hg.mono size) (Nat.le_add_left _ _))), t.trans (correct a).symm⟩

def language (L : Tape → Prop) : Problem := ⟨Tape, id, L⟩

def Writes (M : Machine Tape) (k : Nat) (x y : Tape) : Prop :=
  Run M (fun _ w => w) k M.start ⟨[],x⟩ [] y

def Hard (P : Problem) : Prop :=
  ∀ L : Tape → Prop, PSpace (language L) →
    ∃ (M : Machine Tape) (c : Nat) (p : Nat → Nat), Poly p ∧ ∀ x : Tape, ∃ a : P.Data,
      Writes M (c * (1 + Nat.log2 (x.length + 1))) x (P.code a) ∧
      (P.code a).length ≤ p x.length ∧ (L x ↔ P.yes a)

end Subtail.Section12
