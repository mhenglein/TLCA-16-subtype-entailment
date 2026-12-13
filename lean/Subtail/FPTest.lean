import Subtail.FPDomain
import Subtail.RankQueryCompiler

/-! Local monotone equations on a coloured prefix graph. Each label has at most
one successor. Absent edges supply bottom. Only the endpoint is observed. -/
namespace Subtail.FP
open RankQuery RankQueryCompiler
variable {k : Nat} {D : Type} [Dom D]

instance : EnumF Label where
  generate _ := labels
  mem := mem_labels
  decEq := inferInstance

theorem sub_of_eq {x y : D} (h : x = y) : x ⊑ y := h ▸ Dom.refl _

structure Test (k : Nat) (D : Type) [Dom D] where
  rule : Colour k → (Label → D) → D
  mono : ∀ c, Mono (rule c)
  ok : D → Bool
  up : Mono ok

abbrev At (G : Graph k) := Fin G.size

def row (G : Graph k) (z : At G → D) (i : At G) (l : Label) : D :=
  ((G.edge i l).map z).getD Dom.bot

theorem row_mono (G : Graph k) (i : At G) {z w : At G → D}
    (h : z ⊑ w) : row G z i ⊑ row G w i := by
  intro l
  unfold row
  cases G.edge i l with
  | none => exact Dom.refl _
  | some j => exact h j

namespace Test
variable (T : Test k D)

def sys (G : Graph k) (z : At G → D) (i : At G) :=
  T.rule (G.colour i) (row G z i)

theorem sys_mono (G : Graph k) : Mono (T.sys G) :=
  fun {_ _} h i => T.mono _ (row_mono _ i h)

variable [EnumF D]

def value (G : Graph k) := mu (T.sys G)

theorem value_eq (G : Graph k) (i : At G) :
    T.value G i = T.rule (G.colour i) (row G (T.value G) i) :=
  congrFun (mu_eq (T.sys_mono G)) i

def check (G : Graph k) : Bool :=
  let solved := settle (T.sys G) (T.sys_mono G) 0 (Nat.zero_le _)
  (List.finRange G.size).any fun i => (G.colour i).isEnd && T.ok (solved.val i)

theorem check_prefix (I : Instance k) (B : Reference k) :
    T.check (prefixGraph I B) = true ↔
    T.ok (T.value (prefixGraph I B) ⟨B.word.length, Nat.lt_succ_self _⟩) = true := by
  simp only [check, value, (settle (T.sys (prefixGraph I B)) (T.sys_mono _) 0 (Nat.zero_le _)).property]
  simp only [List.any_eq_true, List.mem_finRange, Bool.and_eq_true,
    true_and]
  constructor
  · rintro ⟨i, hi, h⟩
    have e : i = ⟨B.word.length, Nat.lt_succ_self _⟩ :=
      Fin.ext (of_decide_eq_true hi)
    rwa [e] at h
  · intro h
    exact ⟨⟨B.word.length, Nat.lt_succ_self _⟩, decide_eq_true rfl, h⟩
end Test

/-- Supplying x at the only entrance makes the old equations autonomous. -/
def redirect (a : Bool) (x : D) (c : Colour k) (r : Label → D) (l : Label) : D :=
  if c.isEnd && (l == .S || l == .K a) then x else r l

def old (T : Test k D) (a : Bool) (x : D) (c : Colour k) (r : Label → D) :=
  T.rule (coreMap a c) (redirect a x c r)

variable (T : Test k D) (a : Bool)

theorem old_mono {x y : D} (hx : x ⊑ y) (c : Colour k)
    {r s : Label → D} (h : r ⊑ s) :
    old T a x c r ⊑ old T a y c s := by
  apply T.mono
  intro l
  unfold redirect
  split
  · exact hx
  · exact h l

def baseStep (G : Graph k) (x : D) (z : At G → D) (i : At G) :=
  old T a x (G.colour i) (row G z i)

theorem base_mono (G : Graph k) (x : D) : Mono (baseStep T a G x) :=
  fun {_ _} h i => old_mono T a (Dom.refl _) _ (row_mono _ i h)

variable [EnumF D]

def base (G : Graph k) (x : D) := mu (baseStep T a G x)

theorem base_eq (G : Graph k) (x : D) (i : At G) :
    base T a G x i = old T a x (G.colour i) (row G (base T a G x) i) :=
  congrFun (mu_eq (base_mono T a G x)) i

theorem base_increasing (G : Graph k) : Mono (base T a G) :=
  fun {_ _} h => mu_mono (base_mono T a G _) (base_mono T a G _)
    (fun _ _ => old_mono T a h _ (Dom.refl _))

/-- Isolating a feedback coordinate is exact, including cycles of length one. -/
theorem feedback {V : Type} [Dom V] [EnumF V] (cut : D → V → V)
    (pick : V → D) (hc : ∀ {x y u v}, x ⊑ y → u ⊑ v → cut x u ⊑ cut y v)
    (hp : Mono pick) :
    mu (fun v => cut (pick v) v) =
      mu (cut (mu (fun x => pick (mu (cut x))))) := by
  let A := fun x => mu (cut x)
  let R := fun x => pick (A x)
  let F := fun v => cut (pick v) v
  have cm : ∀ x, Mono (cut x) := fun _ {_ _} h => hc (Dom.refl _) h
  have am : Mono A := fun {x y} h =>
    mu_mono (cm x) (cm y) (fun _ => hc h (Dom.refl _))
  have rm : Mono R := fun {_ _} h => hp (am h)
  have fm : Mono F := fun {_ _} h => hc (hp h) h
  change mu F = A (mu R)
  apply Dom.anti
  · apply mu_le fm
    change cut (R (mu R)) (A (mu R)) ⊑ A (mu R)
    rw [← mu_eq rm]
    exact sub_of_eq (mu_eq (cm _)).symm
  · have bound : A (pick (mu F)) ⊑ mu F := by
      apply mu_le (cm _)
      change F (mu F) ⊑ mu F
      exact sub_of_eq (mu_eq fm).symm
    exact Dom.trans (am (mu_le rm (hp bound))) bound


theorem project {U V : Type} [Dom U] [EnumF U] [Dom V] [EnumF V]
    {f : U → U} {g : V → V} (hf : Mono f) (hg : Mono g) (p : U → V)
    (hp : p Dom.bot = Dom.bot) (comm : ∀ x, p (f x) = g (p x)) :
    p (mu f) = mu g := by
  apply Dom.anti
  · apply mu_ind (fun x => p x ⊑ mu g)
    · rw [hp]; exact Dom.low _
    · intro x h
      rw [comm]
      exact Dom.trans (hg h) (by rw [← mu_eq hg]; exact Dom.refl _)
  · apply mu_le hg
    rw [← comm, ← mu_eq hf]
    exact Dom.refl _

end Subtail.FP
