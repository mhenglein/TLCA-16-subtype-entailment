import Subtail.FPNestLocal
import Subtail.FPNestChain

/-! Exactness at convergence. Approximants need only be below a real
suffix. Maximality makes their witnesses exact at the least solution. -/
namespace Subtail.FP.Nest
open Sparse RankQuery RankQueryCoverage RankQueryFinishTrace
variable {k : Nat} {D : Type} [Dom D] [EnumF D] [Code D]
variable (I : Instance k) (T : Test k D) (B : Reference k) (a : Bool) (S : List D)

abbrev solution := (lift I T a S).value (prefixGraph I B)
abbrev near (i : Pos B) := row (prefixGraph I B) (solution I T B a S) i

theorem cut_input (i : Pos B) (j : Ix S) (x : D) :
    inputs S (near I T B a S i) j x = rows I T B a i (S.get j) := by
  let G := prefixGraph I B
  have read (w : At G → LayerOn S k) (v : At G) :
      inputs S (row G w v) j x = row G (fun u => (w u).1 j) v := by
    funext l
    unfold inputs row
    cases G.edge v l <;> rfl
  have h := project ((lift I T a S).sys_mono G) (base_mono T a G (S.get j))
    (fun w v => (w v).1 j) rfl (by
      intro w
      funext v
      exact congrArg (old T a (S.get j) (G.colour v)) (read w v))
  exact (read (solution I T B a S) i).trans (congrArg (fun w => row G w i) h)

theorem stop_exact (i : Pos B) (q : Fin k) :
    stopAt I T a S (oldColour I B i) (near I T B a S i) q =
      restrict S (pair I T B a i q []) := by
  funext j
  simp only [stopAt, lastT, cut_input, restrict, pair]

theorem more_exact (i : Pos B) (q : Fin k) (b : Bool) (p : Fin k) (rest : List (Bool × Fin k)) :
    prepend I T a S (oldColour I B i) (near I T B a S i) q b
      (restrict S (pair I T B a (adv B i b) p rest)) =
    restrict S (pair I T B a i q ((b,p)::rest)) := by
  funext j
  simp only [prepend,nextT,cut_input,restrict,pair]

def Below (w : Pos B → LayerOn S k) := ∀ i q t, t ∈ ((w i).2.1 q).items →
  ∃ rest, Tail I B i q rest ∧ t ⊑ restrict S (pair I T B a i q rest)

theorem below : Below I T B a S (solution I T B a S) := by
  let G := prefixGraph I B
  let f := (lift I T a S).sys G
  have hf : Mono f := (lift I T a S).sys_mono G
  suffices inv : ∀ w, w ⊑ mu f ∧ Below I T B a S w →
      f w ⊑ mu f ∧ Below I T B a S (f w) from
    (mu_ind (f := f) (fun w => w ⊑ mu f ∧ Below I T B a S w)
      ⟨Dom.low _, by
        intro i q t h
        change t ∈ (Dom.bot : Bag S).items at h
        rw [bot_items] at h
        cases h⟩ inv).2
  rintro w ⟨hw,ih⟩
  refine ⟨Dom.trans (hf hw) (sub_of_eq (mu_eq hf).symm), ?_⟩
  intro i q t ht
  let c := oldColour I B i
  let z := row G w i
  change t ∈ (box (raw I T a S c z q)).items at ht
  have hr := box_mem ht
  have hz : ∀ j x, inputs S z j x ⊑ inputs S (near I T B a S i) j x :=
    fun j _ l => (row_mono G i hw l).1 j
  by_cases he : i.val = B.word.length
  · obtain ⟨hc,rfl⟩ := (raw_end I T a S c z q t (decide_eq_true he)).mp hr
    refine ⟨[],?_,?_⟩
    · have ei : i = endpoint B := Fin.ext he
      exact ei.symm ▸ Tail.last (I := I) (B := B) (q := q) (by simpa [c,ei] using hc)
    · rw [← stop_exact]
      intro j
      have le := (last_mono I T c a q (hz j)).1 (S.get j)
      exact ⟨le,le⟩
  · obtain ⟨hc,b,p,hp,u,hu,rfl⟩ := (raw_more I T a S c z q t (decide_eq_false he)).mp hr
    obtain ⟨rest,ht,le⟩ := ih (adv B i b) p u hu
    refine ⟨(b,p)::rest,.more he hc hp ht,?_⟩
    rw [← more_exact]
    exact prepend_le I T a S c q b hz le

theorem scan_fixed (i : Pos B) (q : Fin k) :
    (solution I T B a S i).2.1 q =
      box (raw I T a S (oldColour I B i) (near I T B a S i) q) :=
  congrArg (fun v => v.2.1 q) ((lift I T a S).value_eq (prefixGraph I B) i)

theorem covers_tail {i : Pos B} {q : Fin k} {rest : List (Bool × Fin k)} (h : Tail I B i q rest) :
    ∃ t ∈ ((solution I T B a S i).2.1 q).items, restrict S (pair I T B a i q rest) ⊑ t := by
  induction h with
  | last hc =>
    rw [scan_fixed, ← stop_exact]
    exact box_cover ((raw_end _ _ _ _ _ _ _ _ (decide_eq_true rfl)).mpr ⟨hc,rfl⟩)
  | @more i q p b rest hn hc hp _ ih =>
    obtain ⟨u,hu,le⟩ := ih
    rw [scan_fixed, ← more_exact]
    let z := near I T B a S i
    let c := oldColour I B i
    obtain ⟨v,hv,hle⟩ := box_cover ((raw_more I T a S c z q _ (decide_eq_false hn)).mpr
      ⟨hc,b,p,hp,u,hu,rfl⟩)
    exact ⟨v,hv,Dom.trans (prepend_le I T a S c (z := z) (w := z) q b
      (fun _ _ => Dom.refl _) le) hle⟩

theorem answer_eq :
    (solution I T B a S (endpoint B)).2.2.2 =
    box (emit I a S (near I T B a S (parent B)) (B.label B.word.length)) := by
  have e : (solution I T B a S (endpoint B)).2.2.2 =
      (near I T B a S (endpoint B) .F).2.2.1 (B.label B.word.length) :=
    congrArg (fun v => v.2.2.2) ((lift I T a S).value_eq (prefixGraph I B) (endpoint B))
  erw [e, near, rowF I B (solution I T B a S)]
  exact congrArg (fun v => v.2.2.1 (B.label B.word.length))
    ((lift I T a S).value_eq (prefixGraph I B) (parent B))


theorem local_sample (hB : SafeReference I B) :
    Sample (Responses I T B a) S (solution I T B a S (endpoint B)).2.2.2.items := by
  rw [answer_eq]
  constructor
  · intro t ht
    obtain ⟨p,hp,hm⟩ := (emit_iff I a S _ _ t).mp (box_mem ht)
    let i := adv B (parent B) a
    obtain ⟨rest,hr,le⟩ := below I T B a S i p t hm
    obtain ⟨u,hu,hle⟩ := covers_tail I T B a S hr
    have eq := box_anti ((solution I T B a S i).2.1 p) hm hu (Dom.trans le hle)
    have he := legal_safe_extension hB (show Legal I B a p rest from ⟨hp,hr⟩)
    let X : Ext I B := ⟨a,p,rest,hB.nonempty,he.firstReturn,he.safe⟩
    exact ⟨_,⟨X,rfl,rfl⟩,Dom.anti (Dom.trans hle (sub_of_eq eq.symm)) le⟩
  · rintro _ ⟨X,rfl,rfl⟩
    have leg := (legal_and_result T X).1
    obtain ⟨t,ht,le⟩ := covers_tail I T B X.a S leg.2
    obtain ⟨u,hu,h⟩ := box_cover ((emit_iff I X.a S (near I T B X.a S (parent B))
      (B.label B.word.length) t).mpr ⟨X.p,leg.1,ht⟩)
    exact ⟨u,hu,Dom.trans le h⟩

end Subtail.FP.Nest
