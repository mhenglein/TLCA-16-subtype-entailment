import Subtail.FPOverlapEval
import Subtail.FPOverlapChain

/-! Strict deletion at a shared interior key, with two legal extensions. -/
namespace Subtail.FP.OverlapWitness
open scoped Subtail.FP.Overlap
open RankQuery RankQueryFinishTrace RankQueryCoverage Recover

def I : Instance 5 where
  initial := 4
  transitions := #v[(none,none),(some 0,none),(none,some 1),(some 2,none),(some 2,none)]
  bad := Vector.replicate 5 false
  final := #v[true,false,false,false,false]
  flags := Vector.replicate 5 (Vector.replicate 5 false)

def B := oneLetter (k := 5) false 0 1

def value (q : Fin 5) (x : Fin 8) : Fin 8 :=
  ⟨x.val / 2 + (if q = 4 then 1 else 0),by split <;> omega⟩

def T : Test 5 (Fin 8) where
  rule c z := if c.isEnd then value c.state (z (.K true)) else z .S
  mono := by
    intro c x y h
    split
    · have a : (x (.K true)).val ≤ (y (.K true)).val := h _
      change (value _ _).val ≤ (value _ _).val
      simp only [value]
      omega
    · exact h _
  ok x := decide (1 ≤ x.val)
  up := fun {_ _} h g => decide_eq_true (Nat.le_trans (of_decide_eq_true g) h)

def cap : Live.Cap (Fin 8) := some ⟨7,Fin.le_last⟩
def plan := Overlap.chainPlan 7
def start := adv B (parent B) true
def path (q : Fin 5) := [(false,q)]
def atKey (s : List (Fin 8)) (q : Fin 5) := vertex I T B true s start 2 (path q)

theorem safe : SafeReference I B :=
  (RankQueryDecision.safeReferenceCheck_correct I B).mp (by decide)

theorem legal : Legal I B true 2 (path 3) ∧ Legal I B true 2 (path 4) :=
  ⟨⟨rfl,.more (by decide) rfl rfl (.last rfl)⟩,⟨rfl,.more (by decide) rfl rfl (.last rfl)⟩⟩

theorem genuine :
    FirstReturnExt I B (RankQuerySound.extRef B ((true,2) :: path 3)) ∧
    FirstReturnExt I B (RankQuerySound.extRef B ((true,2) :: path 4)) :=
  ⟨legal_safe_extension safe legal.1, legal_safe_extension safe legal.2⟩

def invariant (i : Pos B) (q : Fin 5) :=
  2 ≤ q.val ∧ (i = endpoint B → q = 3 ∨ q = 4)

theorem reachable {v : Key B} (h : Trim.Prefix I B true v) :
    invariant v.1 v.2 := by
  induction h with
  | @first q st =>
    have first : ∀ q : Fin 5, step I q true = some (B.label B.word.length) →
        invariant start q := by unfold invariant; decide
    exact first q st
  | @next i p q b _ _ _ st ih =>
    have next : ∀ (p q : Fin 5) (b : Bool), 2 ≤ q.val → step I p b = some q →
        3 ≤ p.val := by decide
    have big := next p q b ih.1 st
    change invariant (adv B i b) p
    exact ⟨by omega,fun _ => (by omega : p = 3 ∨ p = 4)⟩

theorem stops : Live.stopsAt I B true = [3,4] := by
  have first := (Trim.forward_iff I B true _).mpr (.first legal.1.1)
  have h3 : (endpoint B,3) ∈ Trim.forward I B true :=
    Trim.descend I B true first (by decide) rfl (b := false) (p := 3) rfl
  have h4 : (endpoint B,4) ∈ Trim.forward I B true :=
    Trim.descend I B true first (by decide) rfl (b := false) (p := 4) rfl
  have mask : (fun q : Fin 5 => clear I (oldColour I B (endpoint B)) q &&
      decide ((endpoint B,q) ∈ Trim.forward I B true)) =
      (fun q => decide (q = 3 ∨ q = 4)) := by
    funext q
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    constructor
    · exact fun h => (reachable ((Trim.forward_iff I B true _).mp h.2)).2 rfl
    · rintro (rfl | rfl)
      · exact ⟨rfl,h3⟩
      · exact ⟨rfl,h4⟩
  unfold Live.stopsAt Live.candidates
  rw [mask]
  rfl

theorem ranges :
    (List.finRange 8).map (Live.stop I T B true 3).1 = [0,0,1,1,2,2,3,3] ∧
    (List.finRange 8).map (Live.stop I T B true 4).1 = [1,1,2,2,3,3,4,4] := ⟨rfl,rfl⟩

theorem before : Live.chosen I T B true cap = [3,4] := by
  unfold Live.chosen
  rw [stops]
  rfl

theorem selected : Overlap.chosen I T B true plan = [4] := by
  unfold Overlap.chosen
  rw [stops]
  rfl

theorem last_value {i : Pos B} {q : Fin 5} {r : List (Bool × Fin 5)}
    (h : Tail I B i q r) (x : Fin 8) :
    (pair I T B true i q r).2 x = value (Live.terminal q r) x := by
  induction h with
  | last => rfl
  | more _ _ _ _ ih => exact ih

theorem strict :
    let old := Live.model I T B true (Live.chosen I T B true cap) [0]
    let Q := Overlap.chosen I T B true plan
    atKey [0] 3 ∈ nodes B [0] old ∧
    (∀ s, atKey s 4 ∈ nodes B s (Live.model I T B true Q s)) ∧
    ∀ xs : List (Fin 8), atKey (xs ++ [0]) 3 ∉ nodes B (xs ++ [0])
      (Live.model I T B true Q (xs ++ [0])) := by
  have hf := (Trim.forward_iff I B true _).mpr (.first legal.1.1)
  refine ⟨Live.present I T B true _ _ legal.1.2 hf (by rw [before]; exact List.mem_cons_self),
    fun s => Live.present I T B true _ s legal.2.2 hf (by rw [selected]; exact List.mem_singleton_self _),?_⟩
  apply Live.absent_forever I T B true _ _ (Overlap.valid I T B true plan) start 2 (path 3)
  intro hm
  obtain ⟨i,q,r,ht,_,hq,he⟩ := (Live.exact_nodes I T B true _ _ (Overlap.valid I T B true plan) _).mp hm
  rw [selected] at hq
  have e := last_value ht 0
  rw [List.mem_singleton.mp hq] at e
  have eq := congrArg (fun v : Node B [(0 : Fin 8)] => (v.2 0).2) he
  exact (by decide : (1 : Fin 8) ≠ 0) (e.symm.trans eq)

/-- Corresponding endpoints alone do not suffice, even on a chain. -/
def f (x : Fin 4) : Fin 4 := if x = 0 then 0 else 2
def g (x : Fin 4) : Fin 4 := if x.val < 2 then x else 3

theorem crossing :
    Mono f ∧ Mono g ∧ f 0 ⊑ g 0 ∧ f 3 ⊑ g 3 ∧ ¬ f 1 ⊑ g 1 ∧
    Overlap.verify (Overlap.chain 3) f g (Overlap.chain 3).depth 0 3 = false := by
  have hf : ∀ x y : Fin 4, x ⊑ y → f x ⊑ f y := by decide
  have hg : ∀ x y : Fin 4, x ⊑ y → g x ⊑ g y := by decide
  exact ⟨fun {_ _} => hf _ _,fun {_ _} => hg _ _,by decide⟩

#print axioms crossing
#print axioms genuine
#print axioms ranges
#print axioms before
#print axioms selected
#print axioms strict
end Subtail.FP.OverlapWitness
