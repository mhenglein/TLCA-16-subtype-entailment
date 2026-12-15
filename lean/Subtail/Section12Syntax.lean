import Subtail.Section12Stream
import Subtail.ExpressionNormalization

/-! A variable is a delimited binary identifier. The semantic carrier
Fin n and the dictionary are never written out or iterated over. -/
namespace Subtail.Section12
open ExpressionNormalization

structure Names (n : Nat) where
  digits : Fin n → List Bool
  distinct : Function.Injective digits

def ident (bs : List Bool) : Tape := [.start] ++ bs.map Sym.bit ++ [.stop]

variable {n : Nat}

def term (d : Names n) : Expr n → Tape
  | .var i => ident (d.digits i)
  | .bot => [.bot]
  | .prod l r => term d l ++ term d r ++ [.prod]

def pair (d : Names n) (op : Sym) (p : Expr n × Expr n) :=
  term d p.1 ++ term d p.2 ++ [op]

def formula (d : Names n) (G : Input n) (s t : Expr n) :=
  G.flatMap (pair d .le) ++ pair d .ask (s,t)

private theorem digits_prefix (bs cs : List Bool) (u v : Tape)
    (h : bs.map Sym.bit ++ Sym.start :: u = cs.map Sym.bit ++ Sym.start :: v) :
    bs = cs ∧ u = v := by
  induction bs generalizing cs with
  | nil => cases cs <;> simp_all
  | cons b bs ih =>
    cases cs with
    | nil => simp at h
    | cons c cs =>
      simp only [List.map_cons,List.cons_append,List.cons.injEq,Sym.bit.injEq] at h
      obtain ⟨e,f⟩ := ih cs h.2
      exact ⟨by rw [h.1,e],f⟩

/-- The postfix parser can recover the last term, even after an
arbitrary preceding word. In particular distinct subterms get distinct keys. -/
theorem parse_term (d : Names n) (e f : Expr n) (u v : Tape)
    (h : (term d e).reverse ++ u = (term d f).reverse ++ v) :
    e = f ∧ u = v := by
  induction e generalizing f u v with
  | var i =>
    cases f with
    | var j =>
      simp [term,ident,← List.map_reverse] at h
      obtain ⟨k,r⟩ := digits_prefix _ _ _ _ h
      exact ⟨congrArg Expr.var (d.distinct (List.reverse_inj.mp k)),r⟩
    | bot | prod => simp [term,ident] at h
  | bot => cases f <;> simp_all [term,ident]
  | prod l r il ir =>
    cases f with
    | var | bot => simp [term,ident] at h
    | prod a b =>
      simp [term] at h
      obtain ⟨hr,h'⟩ := ir b _ _ h
      obtain ⟨hl,hu⟩ := il a _ _ h'
      exact ⟨by rw [hl,hr],hu⟩

theorem term_distinct (d : Names n) : Function.Injective (term d) :=
  fun e f h => (parse_term d e f [] [] (by rw [h])).1

theorem term_nonempty (d : Names n) (e : Expr n) : term d e ≠ [] := by
  cases e <;> simp [term,ident]

theorem term_clean (d : Names n) (e : Expr n) : Sym.delim ∉ term d e := by
  induction e <;> simp_all [term,ident]

/-- Every expression in the premise list and query is constant-free. -/
structure Free where
  n : Nat
  names : Names n
  G : Input n
  s : Expr n
  t : Expr n
  clean : ∀ e ∈ forest G s t, e.hasBot = false

def constantFree : Problem where
  Data := Free
  code x := formula x.names x.G x.s x.t
  yes x := ExprEntails x.G x.s x.t

end Subtail.Section12
