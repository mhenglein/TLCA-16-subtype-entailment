import Subtail.FPEqualBasis

/-! A true finishing bit needs at most one incoming G bit. The parameter
of the old graph iteration can therefore range over just k+1 probes. -/
namespace Subtail.FP.Equal
open RankQuery RankQueryFinishTrace Live RankQueryCompiler
variable {k : Nat}

def singletonG (p : Fin k) : FinishD k :=
  (Dom.bot, (fun q => decide (p = q)), false)

def basis (k : Nat) : List (FinishD k) :=
  Dom.bot :: (List.finRange k).map singletonG

theorem basis_length (k : Nat) : (basis k).length = k + 1 := by
  simp [basis]

def Witness (x : FinishD k) (f : FinishD k → Bool) :=
  f x = true → ∃ y ∈ basis k, y ⊑ x ∧ f y = true

theorem cut_bit (x : FinishD k) (p : Fin k) : Witness x (fun y => y.2.1 p) := by
  intro hp
  refine ⟨singletonG p, List.mem_cons_of_mem _ (List.mem_map.mpr
    ⟨p,List.mem_finRange _,rfl⟩), ⟨Dom.low _,?_,Dom.low _⟩, decide_eq_true rfl⟩
  intro q h
  have e : p = q := of_decide_eq_true h
  exact e ▸ hp

variable (I : Instance k) (a : Bool) (G : Graph k) (x : FinishD k)

/-- The disjunction in U chooses one predecessor. Clearance in G
cannot introduce a second, independent input requirement. -/
theorem rule_bit (c : Colour k) (z : FinishD k → Label → FinishD k)
    (edge : ∀ b p, Witness x (fun y => (z y (.K b)).2.1 p)) (q : Fin k) :
    Witness x (fun y => finishU I c (z y) q) ∧
    Witness x (fun y => finishG I c (z y) q) := by
  have u : Witness x (fun y => finishU I c (z y) q) := by
    intro hx
    simp only [finishU,Bool.and_eq_true,Bool.or_eq_true,someF_iff] at hx ⊢
    rcases hx with ⟨hc,init | ⟨b,p,st,hit⟩⟩
    · exact ⟨Dom.bot,List.mem_cons_self,Dom.low _,hc,Or.inl init⟩
    · obtain ⟨y,hy,le,pass⟩ := edge b p hit
      exact ⟨y,hy,le,hc,Or.inr ⟨b,p,st,pass⟩⟩
  refine ⟨u,fun h => ?_⟩
  obtain ⟨clear,hit⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨y,hy,le,pass⟩ := u hit
  exact ⟨y,hy,le,Bool.and_eq_true_iff.mpr ⟨clear,pass⟩⟩

theorem iterate_bit (n : Nat) (i : At G) (q : Fin k) :
    Witness x (fun y => (seq (baseStep (finish I) a G y) n i).1 q) ∧
    Witness x (fun y => (seq (baseStep (finish I) a G y) n i).2.1 q) := by
  induction n generalizing i q with
  | zero => exact ⟨fun h => Bool.noConfusion h,fun h => Bool.noConfusion h⟩
  | succ n ih =>
    let z := fun y => redirect a y (G.colour i)
      (row G (seq (baseStep (finish I) a G y) n) i)
    refine rule_bit I x (coreMap a (G.colour i)) z ?_ q
    intro b p
    simp only [z,redirect]
    split
    · exact cut_bit x p
    · simp only [row]
      cases G.edge i (.K b) with
      | none => exact fun h => Bool.noConfusion h
      | some j => exact (ih j p).2

variable (B : Reference k)

/-- At a fresh end U and G vanish. The last bit reads the old endpoint. -/
theorem end_value (q : Fin k) :
    (stop I (finish I) B a q).1 x =
    (Dom.bot, Dom.bot, (base (finish I) a (prefixGraph I B) x (endpoint B)).1 q) := by
  exact congrArg (fun v : FinishD k => ((Dom.bot, Dom.bot, v.1 q) : FinishD k))
    (base_eq (finish I) a (prefixGraph I B) x (endpoint B)).symm

theorem generates_finish (q : Fin k) :
    Generates (basis k) (stop I (finish I) B a q).1 := by
  intro u z below
  rw [end_value]
  refine ⟨Dom.low _,Dom.low _,?_⟩
  intro hit
  obtain ⟨v,hv,le,yes⟩ :=
    (iterate_bit I a (prefixGraph I B) u
      (EnumF.all (D := Pos B → FinishD k)).length (endpoint B) q).1 hit
  have h := below v hv le
  rw [end_value] at h
  exact h.2.2 yes

/-- A true final bit at bottom makes the right stop an upper bound
for every finishing stop. Neither vector can contribute at a fresh end. -/
theorem constant_upper (p : Fin k) (yes : ((stop I (finish I) B a p).1 Dom.bot).2.2 = true)
    (q : Fin k) : stop I (finish I) B a q ⊑ stop I (finish I) B a p := by
  have le : ∀ x, (stop I (finish I) B a q).1 x ⊑ (stop I (finish I) B a p).1 x := by
    intro x
    rw [end_value]
    exact ⟨Dom.low _,Dom.low _,fun _ => (increasing I (finish I) B a p (Dom.low x)).2.2 yes⟩
  exact ⟨le,le⟩

def finishing : Method I (finish I) := fun B a =>
  let row := Poset.entry I (finish I) B a
  let low := row Dom.bot
  let rows := low :: (List.finRange k).map (fun p => row (singletonG p))
  { quick := fun _ p => (Poset.read I (finish I) B a p low).2.2
    scan := probes I (finish I) B a rows
    spec := by
      intro q p
      have cover : Generates (rows.map (fun r => r.val.1)) (stop I (finish I) B a q).1 := by
        simpa only [basis,rows,low,row,List.map_cons,List.map_map,Function.comp_def,Poset.entry]
          using generates_finish I a B q
      rw [Bool.or_eq_true,Poset.read_eq,probes_iff _ _ _ _ _ _ _ cover]
      exact ⟨fun h => h.elim (fun yes => constant_upper I a B p yes q) id,Or.inr⟩ }

end Subtail.FP.Equal
