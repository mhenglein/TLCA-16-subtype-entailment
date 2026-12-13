import Subtail.FPSparseCheck

/-! Lift the sparse Boolean decision to a list of actual endpoint values.
We need the values themselves, since the next level may inspect any of them. -/
namespace Subtail.FP.Nest
open Sparse
variable {D : Type} [Dom D] [EnumF D]
local instance : DecidableEq D := EnumF.decEq

def Cover (P : D → Prop) (ys : List D) : Prop :=
  (∀ y ∈ ys, P y) ∧ ∀ x, P x → ∃ y ∈ ys, x ⊑ y

def finalValue (r : PairT D) := r.2 (mu r.1)

def Realizes (P : PairT D → Prop) (y : D) := ∃ r, P r ∧ finalValue r = y

def Reaches (P : PairT D → Prop) (x : D) := ∃ r, P r ∧ ∃ n, x = seq r.1 n

def Sample (P : PairT D → Prop) (S : List D) (ts : List (Table S)) :=
  (∀ t ∈ ts, ∃ r, P r ∧ restrict S r = t) ∧
    ∀ r, P r → ∃ t ∈ ts, restrict S r ⊑ t

def Regular (P : PairT D → Prop) :=
  ∀ r, P r → Mono r.1 ∧ Mono r.2

variable (S : List D)
abbrev Missing := {x : D // x ∉ S}

def follow (t : Table S) (x : D) : Except (Missing S) D :=
  if h : x ∈ S then
    let v := t (locate x S h).val
    if _up : x ⊑ v.1 ∧ x ≠ v.1 then follow t v.1 else .ok v.2
  else .error ⟨x,h⟩
termination_by above x S
decreasing_by exact (above_step _up.1 _up.2 S).2 h

def Report (r : PairT D) : Except (Missing S) D → Prop
  | .error x => ∃ n, x.val = seq r.1 n
  | .ok y => mu r.1 ∈ S ∧ finalValue r = y

theorem follow_spec (r : PairT D) (hr : Mono r.1) (x : D) (hx : ∃ n, x = seq r.1 n) :
    Report S r (follow S (restrict S r) x) := by
  rw [follow]
  split
  · rename_i h
    have hit : restrict S r (locate x S h).val = (r.1 x,r.2 x) := by
      simp only [restrict,(locate x S h).property]
    rw [hit]
    dsimp only
    split
    · apply follow_spec r hr (r.1 x)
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
      exact ⟨he ▸ h, congrArg r.2 he.symm⟩
  · exact hx
termination_by above x S
decreasing_by
  rename_i h rise
  exact (above_step rise.1 rise.2 S).2 h

def collect : List (Table S) → Except (Missing S) (List D)
  | [] => .ok []
  | t :: ts =>
    match follow S t Dom.bot with
    | .error x => .error x
    | .ok y =>
      match collect ts with
      | .error x => .error x
      | .ok ys => .ok (y::ys)

def Collected (ts : List (Table S)) : Except (Missing S) (List D) → Prop
  | .error x => ∃ t ∈ ts, follow S t Dom.bot = .error x
  | .ok ys => (∀ y ∈ ys, ∃ t ∈ ts, follow S t Dom.bot = .ok y) ∧
              ∀ t ∈ ts, ∃ y ∈ ys, follow S t Dom.bot = .ok y

theorem collected (ts : List (Table S)) : Collected S ts (collect S ts) := by
  induction ts with
  | nil => simp [collect,Collected]
  | cons t ts ih =>
    rw [collect]
    cases h : follow S t Dom.bot with
    | error x => exact ⟨t,List.mem_cons_self,h⟩
    | ok y =>
      cases e : collect S ts with
      | error x =>
        rw [e] at ih
        obtain ⟨u,hu,he⟩ := ih
        exact ⟨u,List.mem_cons_of_mem _ hu,he⟩
      | ok ys =>
        rw [e] at ih
        constructor
        · intro z hz
          rcases List.mem_cons.mp hz with rfl | hz
          · exact ⟨t,List.mem_cons_self,h⟩
          obtain ⟨u,hu,he⟩ := ih.1 _ hz
          exact ⟨u,List.mem_cons_of_mem _ hu,he⟩
        · intro u hu
          rcases List.mem_cons.mp hu with rfl | hu
          · exact ⟨y,List.mem_cons_self,h⟩
          obtain ⟨z,hz,he⟩ := ih.2 _ hu
          exact ⟨z,List.mem_cons_of_mem _ hz,he⟩

variable {P : PairT D → Prop} {ts : List (Table S)}

theorem missing (reg : Regular P) (hs : Sample P S ts) {x : Missing S}
    (h : collect S ts = .error x) : Reaches P x.val := by
  have hc := collected S ts
  rw [h] at hc
  obtain ⟨t,ht,eq⟩ := hc
  obtain ⟨r,hr,rfl⟩ := hs.1 _ ht
  have tr := follow_spec S r (reg _ hr).1 Dom.bot ⟨0,rfl⟩
  rw [eq] at tr
  exact ⟨r,hr,tr⟩

theorem finished (reg : Regular P) (hs : Sample P S ts) {ys : List D}
    (h : collect S ts = .ok ys) : Cover (Realizes P) ys := by
  have hc := collected S ts
  rw [h] at hc
  constructor
  · intro y hy
    obtain ⟨t,ht,eq⟩ := hc.1 _ hy
    obtain ⟨r,hr,rfl⟩ := hs.1 _ ht
    have tr := follow_spec S r (reg _ hr).1 Dom.bot ⟨0,rfl⟩
    rw [eq] at tr
    exact ⟨r,hr,tr.2⟩
  · rintro _ ⟨r,hr,rfl⟩
    obtain ⟨t,ht,le⟩ := hs.2 r hr
    obtain ⟨w,hw,rfl⟩ := hs.1 _ ht
    obtain ⟨y,hy,eq⟩ := hc.2 _ ht
    have tr := follow_spec S w (reg _ hw).1 Dom.bot ⟨0,rfl⟩
    rw [eq] at tr
    obtain ⟨j,hj⟩ := List.get_of_mem tr.1
    have point := le j
    simp only [restrict,hj] at point
    have bound := mu_le (reg _ hr).1 (Dom.trans point.1 (sub_of_eq (mu_eq (reg _ hw).1).symm))
    exact ⟨y,hy,Dom.trans (Dom.trans ((reg _ hr).2 bound) point.2) (sub_of_eq tr.2)⟩

variable {C : List D → Type} (fetch : (s : List D) → C s → List (Table s))
  (add : ∀ s x, C s → C (x::s))

def refineRows (S : List D) (c : C S) : List D × List D :=
  match collect S (fetch S c) with
  | .ok ys => (ys,S)
  | .error x => refineRows (x.val::S) (add S x.val c)
termination_by above (seen S) EnumF.all
decreasing_by exact shorter S x.property

theorem refine_spec (reg : Regular P)
    (valid : ∀ s c, Sample P s (fetch s c))
    (c : C S) (used : ∀ x ∈ S, Reaches P x) :
    Cover (Realizes P) (refineRows fetch add S c).1 ∧
    ∀ x ∈ (refineRows fetch add S c).2, Reaches P x := by
  induction S,c using refineRows.induct fetch add with
  | case1 s c ys h =>
    rw [refineRows,h]
    exact ⟨finished s reg (valid s c) h,used⟩
  | case2 s c x h ih =>
    rw [refineRows,h]
    apply ih
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact missing s reg (valid s c) h
    · exact used _ hy

end Subtail.FP.Nest
