import Subtail.Section12Machine

/-! Concrete representations. Every symbol is one four-bit block.
Every controller has an equivalent literal transition table on Fin n,
including controllers supplied by the two class hypotheses. -/
namespace Subtail.Section12

abbrev Block := Bool × Bool × Bool × Bool

def block : Sym → Block
  | .bit false => (false,false,false,false)
  | .bit true => (false,false,false,true)
  | .start => (false,false,true,false)
  | .stop => (false,false,true,true)
  | .bot => (false,true,false,false)
  | .prod => (false,true,false,true)
  | .le => (false,true,true,false)
  | .ask => (false,true,true,true)
  | .delim => (true,false,false,false)
  | .eqn => (true,false,false,true)
  | .header => (true,false,true,false)
  | .initial => (true,false,true,true)
  | .mark none => (true,true,false,false)
  | .mark (some false) => (true,true,false,true)
  | .mark (some true) => (true,true,true,false)
  | .done => (true,true,true,true)

def symbol : Block → Sym
  | (false,false,false,false) => .bit false
  | (false,false,false,true) => .bit true
  | (false,false,true,false) => .start
  | (false,false,true,true) => .stop
  | (false,true,false,false) => .bot
  | (false,true,false,true) => .prod
  | (false,true,true,false) => .le
  | (false,true,true,true) => .ask
  | (true,false,false,false) => .delim
  | (true,false,false,true) => .eqn
  | (true,false,true,false) => .header
  | (true,false,true,true) => .initial
  | (true,true,false,false) => .mark none
  | (true,true,false,true) => .mark (some false)
  | (true,true,true,false) => .mark (some true)
  | (true,true,true,true) => .done

theorem symbol_block (s : Sym) : symbol (block s) = s := by
  match s with
  | .bit false | .bit true | .mark none | .mark (some true) | .mark (some false)
  | .start | .stop | .bot | .prod | .le | .ask | .delim | .eqn
  | .header | .initial | .done => rfl

theorem block_symbol (b : Block) : block (symbol b) = b := by
  obtain ⟨i,j,k,l⟩ := b
  cases i <;> cases j <;> cases k <;> cases l <;> rfl

def binary (w : Tape) : List Bool :=
  w.flatMap fun s => let (a,b,c,d) := block s; [a,b,c,d]

def unbinary : List Bool → Tape
  | a :: b :: c :: d :: t => symbol (a,b,c,d) :: unbinary t
  | _ => []

theorem binary_exact (w : Tape) :
    (binary w).length = 4 * w.length ∧ unbinary (binary w) = w := by
  induction w with
  | nil => exact ⟨rfl,rfl⟩
  | cons a w ih =>
    rw [show binary (a :: w) = [(block a).1,(block a).2.1,(block a).2.2.1,
        (block a).2.2.2] ++ binary w from rfl]
    exact ⟨by simp [ih.1]; omega, by
      change symbol (block a) :: unbinary (binary w) = _
      rw [symbol_block,ih.2]⟩

private def Covered (α : Type) := ∃ l : List α, ∀ a, a ∈ l

private theorem options {α} (h : Covered α) : Covered (Option α) := by
  obtain ⟨l,hl⟩ := h
  refine ⟨none :: l.map some,fun o => ?_⟩
  cases o <;> simp [hl]

private theorem times {α β} (a : Covered α) (b : Covered β) : Covered (α × β) := by
  obtain ⟨l,hl⟩ := a
  obtain ⟨r,hr⟩ := b
  exact ⟨l.flatMap (fun u => r.map (fun v => (u,v))), fun ⟨u,v⟩ =>
    List.mem_flatMap.mpr ⟨u,hl _,List.mem_map.mpr ⟨v,hr _,rfl⟩⟩⟩

theorem views : ∃ l : List View, ∀ a, a ∈ l := by
  have b : Covered Bool := ⟨[false,true],by intro x; cases x <;> simp⟩
  have a : Covered Sym := by
    obtain ⟨l,hl⟩ := times b (times b (times b b))
    exact ⟨l.map symbol,fun s => List.mem_map.mpr ⟨_,hl _,symbol_block s⟩⟩
  have z := options (options a)
  obtain ⟨l,hl⟩ := times b (times (options a) (times z (times z b)))
  exact ⟨l.map (fun (i,j,k,m,r) => View.mk i j k m r), fun ⟨i,j,k,m,r⟩ =>
    List.mem_map.mpr ⟨(i,j,k,m,r),hl _,rfl⟩⟩

structure Table (E : Type) (n : Nat) where
  start : Fin n
  rows : List ((Fin n × View) × Option (Instruction (Fin n) E))

abbrev Table.machine {E n} (t : Table E n) : Machine E where
  Q := Fin n
  finite := ⟨List.finRange n,List.mem_finRange⟩
  start := t.start
  step q v := (t.rows.lookup (q,v)).join

private theorem lookup {A B : Type} [BEq A] [LawfulBEq A] (f : A → B) (l : List A)
    (a : A) (ha : a ∈ l) :
    (l.map fun x => (x,f x)).lookup a = some (f a) := by
  induction l with
  | nil => cases ha
  | cons x l ih =>
    by_cases h : a = x
    · subst x; simp
    · have ne : (a == x) = false := by simp [h]
      simp [List.lookup,ne,ih (by simpa [h] using ha)]

variable {E : Type}

def rename {Q R : Type} (f : Q → R) (i : Instruction Q E) : Instruction R E :=
  ⟨f i.next,i.dir,i.update,i.emit⟩

theorem table_exists (m : Machine E) :
    ∃ n, ∃ t : Table E n, ∃ f : m.Q → Fin n, f m.start = t.start ∧
      ∀ q v, t.machine.step (f q) v = (m.step q v).map (rename f) := by
  obtain ⟨qs,hq⟩ := m.finite
  have cover (q : m.Q) := List.mem_iff_get.mp (hq q)
  let f (q : m.Q) := Classical.choose (cover q)
  have inv (q : m.Q) : qs.get (f q) = q := Classical.choose_spec (cover q)
  obtain ⟨keys,hk⟩ := times (α := Fin qs.length)
    ⟨List.finRange _,List.mem_finRange⟩ views
  let val (k : Fin qs.length × View) := (m.step (qs.get k.1) k.2).map (rename f)
  refine ⟨_,⟨f m.start,keys.map fun k => (k,val k)⟩,f,rfl,fun q v => ?_⟩
  change ((keys.map fun k => (k,val k)).lookup (f q,v)).join = _
  rw [lookup val keys (f q,v) (hk _)]
  change (m.step (qs.get (f q)) v).map (rename f) = _
  rw [inv]

/-- The same table works for every input and cap, with identical stores
and output in both directions. -/
theorem tabulate (m : Machine E) :
    ∃ n, ∃ t : Table E n, ∀ (out : Store → E → Tape) k h s w,
      Run m out k m.start h s w ↔ Run t.machine out k t.machine.start h s w := by
  obtain ⟨n,t,f,init,step⟩ := table_exists m
  refine ⟨n,t,fun out k h s w => ?_⟩
  suffices ∀ (q : m.Q) h s w, Run m out k q h s w ↔ Run t.machine out k (f q) h s w by
    rw [show t.machine.start = f m.start from init.symm]
    exact this _ _ _ _
  intro q h s w
  constructor
  · intro a
    induction a with
    | halt space last => exact .halt space (by rw [step,last]; rfl)
    | next space i st _ ih =>
      exact Run.next (M := t.machine) (emit := out) space (rename f i) (by rw [step,st]; rfl) ih
  · have back (j : t.machine.Q) (u : Head) (v : Store) (z : Tape)
        (a : Run t.machine out k j u v z) :
        ∀ p : m.Q, f p = j → Run m out k p u v z := by
      induction a with
      | halt space last =>
        intro p eq
        rw [← eq,step] at last
        exact .halt space (by simpa using last)
      | next space i st _ ih =>
        intro p eq
        rw [← eq,step] at st
        obtain ⟨d,hd,rfl⟩ := Option.map_eq_some_iff.mp st
        exact Run.next (M := m) (emit := out) space d hd (ih d.next rfl)
    exact fun a => back (f q) h s w a q rfl

end Subtail.Section12
