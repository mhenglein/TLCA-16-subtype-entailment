import Subtail.Section12Syntax

/-! A stack-height check for raw strings. The grammar admits empty names
and repeated names, but no constants, broken identifiers or extra terms. -/
namespace Subtail.Section12.Syntax
open ExpressionNormalization

inductive Mode where | terms | name | accept
  deriving DecidableEq

def token (q : Mode) (two more : Bool) (a : Sym) : Option (Mode × Edit) :=
  match q,a with
  | .terms,.start => some (.name,⟨0,[]⟩)
  | .name,.bit _ => some (.name,⟨0,[]⟩)
  | .name,.stop => some (.terms,⟨0,[[]]⟩)
  | .terms,.prod => if two then some (.terms,⟨1,[]⟩) else none
  | .terms,.le => if two && !more then some (.terms,⟨2,[]⟩) else none
  | .terms,.ask => if two && !more then some (.accept,⟨2,[]⟩) else none
  | _,_ => none

def step (q : Mode) (s : Store) (a : Sym) :=
  token q s.tail.head?.isSome (!(s.drop 2).isEmpty) a

def valid (q : Mode) (s : Store) : Tape → Bool
  | [] => decide (q = .accept)
  | a :: w =>
    match step q s a with
    | none => false
    | some (r,d) => valid r (edit d s) w

variable {n : Nat}

theorem bits (bs : List Bool) (s : Store) (w : Tape) :
    valid .name s (bs.map Sym.bit ++ w) = valid .name s w := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp [valid,step,token,edit,ih]

theorem one (d : Names n) (e : Expr n) (h : e.hasBot = false) (s : Store) (w : Tape) :
    valid .terms s (term d e ++ w) = valid .terms ([] :: s) w := by
  induction e generalizing s w with
  | bot => cases h
  | var i =>
    simp [term,ident,valid,step,token,edit,fill,bits]
  | prod l r il ir =>
    simp only [Expr.hasBot,Bool.or_eq_false_iff] at h
    rw [term,List.append_assoc,List.append_assoc,il h.1,ir h.2]
    rfl

def clean (G : Input n) := ∀ p ∈ G, p.1.hasBot = false ∧ p.2.hasBot = false

theorem many (d : Names n) (G : Input n) (h : clean G) (w : Tape) :
    valid .terms [] (G.flatMap (pair d .le) ++ w) = valid .terms [] w := by
  induction G with
  | nil => rfl
  | cons p G ih =>
    obtain ⟨a,b⟩ := h p List.mem_cons_self
    rw [List.flatMap_cons,List.append_assoc,pair,List.append_assoc,List.append_assoc,
      one _ _ a, one _ _ b]
    exact ih (fun c hc => h c (List.mem_cons_of_mem _ hc))

theorem complete (u : Free) : valid .terms [] (constantFree.code u) = true := by
  have g : clean u.G := by
    intro p hp
    have mem (e : Expr u.n) (he : e ∈ [p.1,p.2]) := u.clean e
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_flatMap.mpr ⟨p,hp,he⟩)))
    exact ⟨mem _ (by simp),mem _ (by simp)⟩
  change valid .terms [] (formula u.names u.G u.s u.t) = _
  rw [formula,many _ _ g,pair,List.append_assoc,
      one _ u.s (u.clean _ (by simp [forest])),one _ u.t (u.clean _ (by simp [forest]))]
  rfl

/-! For soundness use a finite semantic dictionary covering all bit strings
up to the input length. The machine never builds this dictionary. -/

private theorem cover (xs : List (List Bool)) :
    ∃ n, ∃ d : Names n, ∀ v ∈ xs, ∃ i, d.digits i = v := by
  induction xs with
  | nil => exact ⟨0,⟨Fin.elim0,fun i => Fin.elim0 i⟩,by simp⟩
  | cons x xs ih =>
    obtain ⟨n,d,h⟩ := ih
    by_cases hx : ∃ i, d.digits i = x
    · exact ⟨n,d,fun v hv => (List.mem_cons.mp hv).elim (fun e => e.symm ▸ hx) (h v)⟩
    · have inj : Function.Injective (Fin.cases x d.digits) := by
        intro i j
        refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
          simp only [Fin.cases_zero, Fin.cases_succ]
        · exact fun _ => trivial
        · exact fun e => False.elim (hx ⟨_,e.symm⟩)
        · exact fun e => False.elim (hx ⟨_,e⟩)
        · exact fun e => congrArg Fin.succ (d.distinct e)
      refine ⟨n+1,⟨Fin.cases x d.digits,inj⟩,fun v hv => ?_⟩
      rcases List.mem_cons.mp hv with rfl | hv
      · exact ⟨0,rfl⟩
      · obtain ⟨i,e⟩ := h v hv
        exact ⟨i.succ,e⟩

private theorem dictionary (k : Nat) :
    ∃ n, ∃ d : Names n, ∀ v, List.length v ≤ k → ∃ i, d.digits i = v := by
  have all : ∃ L : List (List Bool), ∀ v, v.length ≤ k → v ∈ L := by
    induction k with
    | zero => exact ⟨[[]],by simp⟩
    | succ k ih =>
      obtain ⟨L,h⟩ := ih
      refine ⟨[] :: (L.map (false :: ·) ++ L.map (true :: ·)), fun v hv => ?_⟩
      cases v with
      | nil => exact List.mem_cons_self
      | cons a v => cases a <;> simp [h v (by simpa using hv)]
  obtain ⟨L,h⟩ := all
  obtain ⟨n,d,t⟩ := cover L
  exact ⟨n,d,fun v hv => t v (h v hv)⟩

def stack (e : List (Expr n)) : Store := e.map (fun _ => [])
def prefixCode (d : Names n) (g : Input n) (e : List (Expr n)) :=
  g.flatMap (pair d .le) ++ e.reverse.flatMap (term d)

inductive Parsed (d : Names n) : Mode → Store → Tape → Prop
  | terms (g : Input n) (es : List (Expr n)) (hg : clean g)
      (he : ∀ e ∈ es, e.hasBot = false) :
      Parsed d .terms (stack es) (prefixCode d g es)
  | name {s w} (p : Parsed d .terms s w) (bs : List Bool) :
      Parsed d .name s (w ++ [.start] ++ bs.map Sym.bit)
  | accept (u : Free) : Parsed d .accept [] (constantFree.code u)

private theorem comparePair (d : Names n) (g : Input n) (l r : Expr n)
    (hg : clean g) (hl : l.hasBot = false) (hr : r.hasBot = false) :
    Parsed d .terms [] (prefixCode d g [r,l] ++ [.le]) ∧
    Parsed d .accept [] (prefixCode d g [r,l] ++ [.ask]) := by
  have new : clean (g ++ [(l,r)]) := by
    intro p hp
    rcases List.mem_append.mp hp with h | h
    · exact hg p h
    · obtain rfl := List.mem_singleton.mp h
      exact ⟨hl,hr⟩
  have hh : ∀ e ∈ forest g l r, e.hasBot = false := by
    intro e he
    simp only [forest,List.mem_cons,List.mem_flatMap,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | ⟨p,hp,rfl | rfl⟩
    · exact hl
    · exact hr
    · exact (hg p hp).1
    · exact (hg p hp).2
  constructor
  · simpa [prefixCode,pair,stack] using Parsed.terms (d := d) (g ++ [(l,r)]) [] new (by simp)
  · simpa [prefixCode,pair,constantFree,formula] using Parsed.accept (d := d) ⟨n,d,g,l,r,hh⟩

private theorem preserve {d : Names n} {q s w a q' e}
    (p : Parsed d q s w) (names : ∀ v, List.length v ≤ w.length → ∃ i, d.digits i = v)
    (ok : step q s a = some (q',e)) : Parsed d q' (edit e s) (w ++ [a]) := by
  cases p with
  | accept => cases a <;> simp [step,token] at ok
  | name p bs =>
    cases a <;> simp [step,token] at ok
    · obtain ⟨rfl,rfl⟩ := ok
      rename_i b
      simpa [edit] using Parsed.name (d := d) p (bs ++ [b])
    · obtain ⟨rfl,rfl⟩ := ok
      obtain ⟨i,hi⟩ := names bs (by simp; omega)
      cases p with
      | terms g es hg he =>
        simpa [edit,fill,stack,prefixCode,term,ident,hi] using
          Parsed.terms (d := d) g (.var i :: es) hg (by simp [Expr.hasBot]; exact he)
  | terms g es hg he =>
    cases a <;> simp [step,token] at ok
    · obtain ⟨rfl,rfl⟩ := ok
      simpa [edit] using Parsed.name (d := d) (.terms g es hg he) []
    · match es with
      | [] | [_] => simp [stack] at ok
      | r :: l :: es =>
        simp [stack] at ok
        obtain ⟨rfl,rfl⟩ := ok
        simp at he
        simpa [stack,prefixCode,edit,term] using
          Parsed.terms (d := d) g (.prod l r :: es) hg (by simp [he,Expr.hasBot]; exact he.2.2)
    · match es with
      | [] | [_] | _ :: _ :: _ :: _ => simp [stack] at ok
      | [r,l] =>
        simp [stack] at ok
        obtain ⟨rfl,rfl⟩ := ok
        simp at he
        exact (comparePair d g l r hg he.2 he.1).1
    · match es with
      | [] | [_] | _ :: _ :: _ :: _ => simp [stack] at ok
      | [r,l] =>
        simp [stack] at ok
        obtain ⟨rfl,rfl⟩ := ok
        simp at he
        exact (comparePair d g l r hg he.2 he.1).2

theorem valid_iff (w : Tape) :
    valid .terms [] w = true ↔ ∃ u, constantFree.code u = w := by
  refine ⟨fun hw => ?_, fun ⟨u,e⟩ => e ▸ complete u⟩
  obtain ⟨n,d,hd⟩ := dictionary w.length
  suffices ∀ v q s t, Parsed d q s t → t.length + v.length ≤ w.length →
      valid q s v = true → ∃ u, constantFree.code u = t ++ v by
    simpa using this w .terms [] [] (.terms [] [] (by simp [clean]) (by simp)) (by simp) hw
  intro v
  induction v with
  | nil =>
    intro q s t p _ h
    simp [valid] at h
    subst q
    cases p with | accept u => exact ⟨u, by simp⟩
  | cons a v ih =>
    intro q s t p size h
    rw [valid] at h
    cases e : step q s a with
    | none => simp [e] at h
    | some j =>
      obtain ⟨r,b⟩ := j
      simp [e] at h
      simp only [List.length_cons] at size
      have post := preserve p (fun i hi => hd i (by omega)) e
      simpa using ih _ _ _ post (by simp; omega) h

end Subtail.Section12.Syntax
