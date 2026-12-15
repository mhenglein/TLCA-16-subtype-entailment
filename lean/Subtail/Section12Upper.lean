import Subtail.Section12Guard

/-! Proposition 12.1. Compile a flat guarded problem in one pass. -/
namespace Subtail.Section12.Upper
open ExpressionNormalization

/-- The newest word (a) represents the right child. For each product
write its guard and defining equation before discarding both children. -/
def rules : Rules
  | .start => (⟨0,[[.lit [.start]]]⟩, [])
  | .bit b => (⟨1,[[.a,.lit [.bit b]]]⟩, [])
  | .stop => (⟨1,[[.a,.lit [.stop]]]⟩, [.lit [.le],.a,.lit [.stop,.delim,.delim]])
  | .bot => (⟨0,[[.lit [.bot]]]⟩, [.lit [.le,.bot,.delim,.delim]])
  | .prod => (⟨2,[[.b,.a,.lit [.prod]]]⟩,
      [.lit [.le],.b,.a,.lit [.prod,.delim,.delim,.eqn],
       .b,.a,.lit [.prod,.delim],.b,.lit [.delim],.a,.lit [.delim]])
  | .le => (⟨2,[]⟩,[.lit [.le],.b,.lit [.delim],.a,.lit [.delim]])
  | .ask => (⟨2,[]⟩,[.lit [.eqn,.delim,.delim,.delim,.ask],.b,.lit [.delim],.a,.lit [.delim]])
  | _ => (⟨0,[]⟩, [])

theorem linear : LinearPass rules 9 := by
  constructor
  · intro a s
    match s with
    | [] | [_] | _ :: _ :: _ =>
      cases a <;> simp [rules,edit,fill,expand,first,second,charge] <;> omega
  · intro a s
    have := top_cost s
    cases a <;> simp [rules,fill,expand] <;> omega

variable {n : Nat}

theorem scan_bits (bs : List Bool) (v : Tape) (s : Store) :
    scan rules (v :: s) (bs.map Sym.bit) = ((v ++ bs.map Sym.bit) :: s,[]) := by
  induction bs generalizing v with
  | nil => simp [scan]
  | cons b bs ih =>
    change scan rules ((v ++ [.bit b]) :: s) (bs.map Sym.bit) =
      ((v ++ (b :: bs).map Sym.bit) :: s, [])
    rw [ih]
    simp

theorem scan_var (d : Names n) (i : Fin n) (s : Store) :
    scan rules s (ident (d.digits i)) =
      (ident (d.digits i) :: s, (defs d (.var i)).flatMap writeAtom) := by
  unfold ident
  rw [scan_append,scan_append]
  have start : scan rules s [.start] = ([.start] :: s,[]) := rfl
  rw [start]
  simp only [scan_bits]
  simp [defs,writeAtom,writeName,key,full,term,ident,scan,rules,edit,fill,expand,first]

theorem scan_term (d : Names n) (e : Expr n) (s : Store) :
    scan rules s (term d e) = (term d e :: s,(defs d e).flatMap writeAtom) := by
  induction e generalizing s with
  | var i => exact scan_var d i s
  | bot => rfl
  | prod l r il ir =>
    rw [term, scan_append, scan_append, il]
    simp only [ir]
    simp [defs,writeAtom,writeName,key,full,term,scan,rules,edit,fill,expand,first,second]

theorem scan_clause (d : Names n) (p : Expr n × Expr n) (s : Store) :
    scan rules s (pair d .le p) = (s,(clause d p).flatMap writeAtom) := by
  unfold pair
  rw [scan_append,scan_append,scan_term]
  simp only [scan_term]
  simp [clause,writeAtom,writeName,key,scan,rules,edit,fill,expand,first,second]

theorem scan_list (d : Names n) (G : Input n) (s : Store) :
    scan rules s (G.flatMap (pair d .le)) =
      (s,(G.flatMap (clause d)).flatMap writeAtom) := by
  induction G with
  | nil => rfl
  | cons p G ih =>
    rw [List.flatMap_cons, scan_append, scan_clause]
    simp [ih]

theorem output (u : Free) :
    scan rules [] (constantFree.code u) = ([], restricted.code (translate u)) := by
  change scan rules [] (formula u.names u.G u.s u.t) = _
  unfold formula
  rw [scan_append,scan_list]
  unfold pair
  rw [scan_append,scan_append,scan_term]
  simp only [scan_term]
  simp [restricted,translate,writeAtom,writeName,key,full,scan,rules,edit,fill,expand,first,second]

/-- With N input symbols, at most 2N work cells and 9(2N+1)N output
symbols. The sum of store scans, charging even an empty store, is
bounded by (2N+1)N. The hidden tape-simulation factor is machine-fixed. -/
theorem resources (u : Free) :
    let w := constantFree.code u
    let y := restricted.code (translate u)
    Run (scanner rules) fill (2 * w.length) () ⟨[],w⟩ [] y ∧
    LinearPass.volume rules [] w ≤ (2 * w.length + 1) * w.length ∧
    y.length ≤ 9 * ((2 * w.length + 1) * w.length) := by
  let w := constantFree.code u
  have h : charge [] + 2 * w.length ≤ 2 * w.length := by simp [charge]
  have e : (scan rules [] w).2 = restricted.code (translate u) := congrArg Prod.snd (output u)
  obtain ⟨i,j⟩ := linear.cost [] w h
  exact ⟨e ▸ linear.run [] [] w h, i, by rw [← e]; exact Nat.le_trans j (Nat.mul_le_mul_left _ i)⟩

theorem reduction (u : Free) :
    Exec (LinearPass.bound 9 (constantFree.code u).length)
      (.stage (scanner rules)) (constantFree.code u) (restricted.code (translate u)) := by
  have h := linear.execute (constantFree.code u)
  rw [output] at h
  exact h

/-- Only the restricted target space theorem is imported as a hypothesis. -/
theorem membership (hNP : PSpace restricted) : PSpace constantFree :=
  precompose (P := constantFree) (R := restricted) translate (scanner rules) (LinearPass.poly 9) reduction correct hNP

end Subtail.Section12.Upper
