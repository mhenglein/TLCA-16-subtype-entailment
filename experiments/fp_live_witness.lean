import Subtail.FPLiveEval

/-! Strict deletion at a shared interior key, with two legal extensions. -/
namespace Subtail.FP.LiveWitness
open RankQuery RankQueryFinishTrace RankQueryCoverage Recover

def I : Instance 5 where
  initial := 4
  transitions := #v[(none,none),(some 0,none),(none,some 1),(some 2,none),(some 2,none)]
  bad := Vector.replicate 5 false
  final := #v[true,false,false,false,false]
  flags := Vector.replicate 5 (Vector.replicate 5 false)

def B := oneLetter (k := 5) false 0 1

def T : Test 5 Bool where
  rule c z := if c.isEnd then c.state == 4 else z .S
  mono := by intro c x y h; split; exact Dom.refl _; exact h _
  ok := id
  up := fun {_ _} h => h

def cap : Live.Cap Bool := some ⟨true,fun _ _ => rfl⟩
def start := adv B (parent B) true
def path (q : Fin 5) := [(false,q)]
def atKey (s : List Bool) (q : Fin 5) := vertex I T B true s start 2 (path q)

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

theorem selected : Live.chosen I T B true cap = [4] := by
  unfold Live.chosen
  rw [stops]
  rfl

theorem last_value {i : Pos B} {q : Fin 5} {r : List (Bool × Fin 5)}
    (h : Tail I B i q r) (x : Bool) :
    (pair I T B true i q r).2 x = (Live.terminal q r == 4) := by
  induction h with
  | last => rfl
  | more _ _ _ _ ih => exact ih

theorem strict :
    let old := Trim.model I T B true [false]
    atKey [false] 3 ∈ nodes B [false] old ∧
    (∀ s, atKey s 4 ∈ nodes B s (Live.model I T B true (Live.chosen I T B true cap) s)) ∧
    ∀ xs : List Bool, atKey (xs ++ [false]) 3 ∉ nodes B (xs ++ [false])
      (Live.model I T B true (Live.chosen I T B true cap) (xs ++ [false])) := by
  have hf := (Trim.forward_iff I B true _).mpr (.first legal.1.1)
  refine ⟨Trim.present I T B true _ legal.1.2 hf,
    fun s => Live.present I T B true _ s legal.2.2 hf (by rw [selected]; exact List.mem_singleton_self _),?_⟩
  apply Live.absent_forever I T B true _ _ (Live.valid I T B true cap) start 2 (path 3)
  intro hm
  obtain ⟨i,q,r,ht,_,hq,he⟩ := (Live.exact_nodes I T B true _ _ (Live.valid I T B true cap) _).mp hm
  rw [selected] at hq
  have e := last_value ht false
  rw [List.mem_singleton.mp hq] at e
  have eq := congrArg (fun v : Node B [false] => (v.2 0).2) he
  exact Bool.noConfusion (e.symm.trans eq)

#print axioms genuine
#print axioms strict
end Subtail.FP.LiveWitness
