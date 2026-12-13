import Subtail.FPSparse

/-! Follow a single response until it settles or needs a fresh row. -/
namespace Subtail.FP.Sparse
variable {k : Nat} {D : Type} [Dom D] [EnumF D]
variable (T : Test k D) (S : List D)
local instance : DecidableEq D := EnumF.decEq

inductive Reply (S : List D) where
  | ask (x : D) (fresh : x ∉ S)
  | done (b : Bool)

/-- Construct the finite index directly from membership. -/
def locate (x : D) : (xs : List D) → x ∈ xs → {j : Ix xs // xs.get j = x}
  | [], h => False.elim (List.not_mem_nil h)
  | y::ys, h =>
    if e : x = y then ⟨⟨0,Nat.zero_lt_succ _⟩,e.symm⟩
    else
      let j := locate x ys ((List.mem_cons.mp h).resolve_left e)
      ⟨j.val.succ,j.property⟩

def walk (t : Table S) (x : D) : Reply S :=
  if h : x ∈ S then
    let v := t ((locate x S h).val)
    if _rise : x ⊑ v.1 ∧ x ≠ v.1 then walk t v.1 else .done (T.ok v.2)
  else .ask x h
termination_by above x S
decreasing_by exact (above_step _rise.1 _rise.2 S).2 h

def Trace (r : PairT D) : Reply S → Prop
  | .ask x _ => ∃ n, x = seq r.1 n
  | .done b => mu r.1 ∈ S ∧ b = wins T r

theorem walk_trace (r : PairT D) (hr : Mono r.1) (x : D) (hx : ∃ n, x = seq r.1 n) :
    Trace T S r (walk T S (restrict S r) x) := by
  rw [walk]
  split
  · rename_i h
    have hit : restrict S r ((locate x S h).val) = (r.1 x,r.2 x) := by simp only [restrict,(locate x S h).property]
    rw [hit]
    dsimp only
    split
    · rename_i rise
      apply walk_trace r hr (r.1 x)
      obtain ⟨n,rfl⟩ := hx
      exact ⟨n+1,rfl⟩
    · rename_i stop
      have up (n : Nat) : seq r.1 n ⊑ seq r.1 (n+1) := by
        induction n with
        | zero => exact Dom.low _
        | succ _ ih => exact hr ih
      obtain ⟨n,rfl⟩ := hx
      have fixed : seq r.1 n = r.1 (seq r.1 n) :=
        Decidable.byContradiction fun ne => stop ⟨up n,ne⟩
      have he := Dom.anti (seq_le hr n) (mu_le hr (sub_of_eq fixed.symm))
      exact ⟨he ▸ h, congrArg (fun y => T.ok (r.2 y)) he⟩
  · exact hx
termination_by above x S
decreasing_by
  rename_i h rise
  exact (above_step rise.1 rise.2 S).2 h

/-- Skip rejected representatives. A missing row causes a full restart. -/
def inspect : List (Table S) → Reply S
  | [] => .done false
  | t :: ts =>
    match walk T S t Dom.bot with
    | .done false => inspect ts
    | other => other

theorem inspect_spec (ts : List (Table S)) :
    (inspect T S ts = .done false ∧ ∀ t ∈ ts, walk T S t Dom.bot = .done false) ∨
    (∃ t ∈ ts, walk T S t Dom.bot = inspect T S ts ∧ inspect T S ts ≠ .done false) := by
  induction ts with
  | nil => exact .inl ⟨rfl,by simp⟩
  | cons t ts ih =>
    rw [inspect]
    cases h : walk T S t Dom.bot with
    | ask x hx => exact .inr ⟨t,List.mem_cons_self,h,by intro e; cases e⟩
    | done b =>
      cases b
      · rcases ih with ⟨e,hs⟩ | ⟨u,hu,he,hn⟩
        · exact .inl ⟨e,fun v hv => (List.mem_cons.mp hv).elim
            (fun hv => hv.symm ▸ h) (hs v)⟩
        · exact .inr ⟨u,List.mem_cons_of_mem _ hu,he,hn⟩
      · exact .inr ⟨t,List.mem_cons_self,h,by intro e; cases e⟩

end Subtail.FP.Sparse
