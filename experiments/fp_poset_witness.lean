import Subtail.FPPosetEval

/-! Strict deletion at a shared interior key, with two legal extensions. -/
namespace Subtail.FP.PosetWitness
open RankQuery RankQueryFinishTrace RankQueryCoverage Recover

def I : Instance 5 where
  initial := 4
  transitions := #v[(none,none),(some 0,none),(none,some 1),(some 2,none),(some 2,none)]
  bad := Vector.replicate 5 false
  final := #v[true,false,false,false,false]
  flags := Vector.replicate 5 (Vector.replicate 5 false)

def B := oneLetter (k := 5) false 0 1

abbrev D := Bool × Bool

def value (q : Fin 5) (x : D) : D :=
  (if q = 4 then x.1 else x.1 && x.2,false)

def T : Test 5 D where
  rule c z := if c.isEnd then value c.state (z (.K true)) else z .S
  mono := by
    intro c x y h
    split
    · have le := h (.K true)
      refine ⟨?_,Dom.refl _⟩
      simp only [value]
      split
      · exact le.1
      · intro hxy
        simp only [Bool.and_eq_true] at hxy ⊢
        exact ⟨le.1 hxy.1,le.2 hxy.2⟩
    · exact h _
  ok x := x.1
  up := fun {_ _} h => h.1

def plan : Overlap.Plan D := Overlap.fromCap (some ⟨(true,true),fun _ =>
  ⟨fun _ => rfl,fun _ => rfl⟩⟩)
def middle : D := (true,false)
def start := adv B (parent B) true
def path (q : Fin 5) := [(false,q)]
def atKey (s : List D) (q : Fin 5) := vertex I T B true s start 2 (path q)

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
    EnumF.all.map (Live.stop I T B true 3).1 =
      [(false,false),(false,false),(false,false),(true,false)] ∧
    EnumF.all.map (Live.stop I T B true 4).1 =
      [(false,false),(false,false),(true,false),(true,false)] := ⟨rfl,rfl⟩

theorem before : Overlap.chosen I T B true plan = [3,4] := by
  unfold Overlap.chosen
  rw [stops]
  rfl

theorem selected : Poset.chosen I T B true plan = [4] := by
  unfold Poset.chosen
  rw [stops]
  rfl

theorem withoutPlan : Poset.chosen I T B true none = [4] := by
  unfold Poset.chosen
  rw [stops]
  rfl

theorem last_value {i : Pos B} {q : Fin 5} {r : List (Bool × Fin 5)}
    (h : Tail I B i q r) (x : D) :
    (pair I T B true i q r).2 x = value (Live.terminal q r) x := by
  induction h with
  | last => rfl
  | more _ _ _ _ ih => exact ih

theorem strict :
    let old := Live.model I T B true (Overlap.chosen I T B true plan) [middle]
    let Q := Poset.chosen I T B true plan
    atKey [middle] 3 ∈ nodes B [middle] old ∧
    (∀ s, atKey s 4 ∈ nodes B s (Live.model I T B true Q s)) ∧
    ∀ xs : List D, atKey (xs ++ [middle]) 3 ∉ nodes B (xs ++ [middle])
      (Live.model I T B true Q (xs ++ [middle])) := by
  have hf := (Trim.forward_iff I B true _).mpr (.first legal.1.1)
  refine ⟨Live.present I T B true _ _ legal.1.2 hf (by rw [before]; exact List.mem_cons_self),
    fun s => Live.present I T B true _ s legal.2.2 hf (by rw [selected]; exact List.mem_singleton_self _),?_⟩
  apply Live.absent_forever I T B true _ _ (Poset.valid I T B true plan) start 2 (path 3)
  intro hm
  obtain ⟨i,q,r,ht,_,hq,he⟩ := (Live.exact_nodes I T B true _ _ (Poset.valid I T B true plan) _).mp hm
  rw [selected] at hq
  have e := last_value ht middle
  rw [List.mem_singleton.mp hq] at e
  have eq := congrArg (fun v : Node B [middle] => (v.2 0).2) he
  exact (by decide : (true,false) ≠ (false,false)) (e.symm.trans eq)

/-- Two monotone rows agree at bottom and top but cross in the middle. -/
def left (x : D) : D := (x.1,false)
def right (x : D) : D := (x.2,false)

theorem crossing :
    Mono left ∧ Mono right ∧ left (false,false) = right (false,false) ∧
      left (true,true) = right (true,true) ∧
      Poset.decideOn Dom.le Dom.le left right EnumF.all = false ∧
      Poset.decideOn Dom.le Dom.le right left EnumF.all = false :=
  ⟨fun {_ _} h => ⟨h.1,Dom.refl _⟩,fun {_ _} h => ⟨h.2,Dom.refl _⟩,rfl,rfl,rfl,rfl⟩

/-- Equality on two points has neither bottom nor top. A repetition
and a different order of enumeration do not affect the answer. -/
example : Poset.decideOn Eq Eq id id [true,false,true] = true := rfl
example : Poset.decideOn Eq Eq id (fun _ => true) [false,true] = false := rfl
example : Poset.decideOn Eq Eq (id : Empty → Empty) id [] = true := rfl

#print axioms crossing
#print axioms genuine
#print axioms ranges
#print axioms before
#print axioms selected
#print axioms strict
end Subtail.FP.PosetWitness
