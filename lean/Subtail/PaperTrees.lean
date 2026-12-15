import Subtail.TLCA16

/-!
# Partial trees in Section 14

The graph of a partial labelling is a predicate, with no computability,
depth or regularity restriction. Only the semantic correspondence uses
classical choice. The executable decision still takes finite expressions.
-/
namespace Subtail.PaperTrees
open TLCA16 (Label)
open ExplicitTopDecision (Expr Input)

structure Tree where
  node : Word → Label → Prop
  unique : ∀ {w a b}, node w a → node w b → a = b
  root : ∃ l, node [] l
  child : ∀ w a, (∃ l, node (w ++ [a]) l) ↔ node w .prod

def domain (t : Tree) (w : Word) := ∃ l, t.node w l

/-- A node with a strict descendant is a product. -/
theorem ancestor (t : Tree) (u : Word) (a : Bool) (v : Word) :
    domain t (u ++ a :: v) → t.node u .prod := by
  induction v generalizing u a with
  | nil => exact (t.child u a).mp
  | cons b v ih =>
    intro h
    apply (t.child u a).mp
    exact ⟨_, ih (u ++ [a]) b (by simpa using h)⟩

theorem closed (t : Tree) : TreeSemantics.PrefixClosed (domain t) := by
  intro u v h
  cases v with
  | nil => simpa using h
  | cons a v => exact ⟨_, ancestor t u a v h⟩

/-- Follow the path to its endpoint or to an earlier leaf. -/
def Seen (t : Tree) (w : Word) (l : Label) :=
  ∃ u, u <+: w ∧ t.node u l ∧ (l = .prod → u = w)

theorem seen_exists (t : Tree) (w : Word) : ∃ l, Seen t w l := by
  suffices ∀ v : Word, ∃ l, Seen t v.reverse l by
    simpa using this w.reverse
  intro v
  induction v with
  | nil =>
    obtain ⟨l,h⟩ := t.root
    exact ⟨l, [], List.prefix_rfl, h, fun _ => rfl⟩
  | cons a v ih =>
    rw [List.reverse_cons]
    obtain ⟨l, u, hu, hn, he⟩ := ih
    by_cases hp : l = .prod
    · subst l
      rw [he rfl] at hn
      obtain ⟨b,hb⟩ := (t.child _ a).mpr hn
      exact ⟨b, _, List.prefix_rfl, hb, fun _ => rfl⟩
    · exact ⟨l, u, List.prefix_append_of_prefix hu, hn, fun h => (hp h).elim⟩

theorem seen_unique {t : Tree} {w : Word} {a b : Label}
    (h : Seen t w a) (k : Seen t w b) : a = b := by
  obtain ⟨u, hu, ha, ea⟩ := h
  obtain ⟨v, hv, hb, eb⟩ := k
  suffices u = v by subst v; exact t.unique ha hb
  have step {x y : Word} {l : Label} (hxy : x <+: y) (hyw : y <+: w)
      (hx : t.node x l) (ex : l = .prod → x = w) (hy : domain t y) : x = y := by
    obtain ⟨s, rfl⟩ := hxy
    cases s with
    | nil => simp
    | cons c s =>
      have e := ex (t.unique hx (ancestor t x c s hy))
      exact (List.prefix_append _ _).eq_of_length_le (e.symm ▸ hyw.length_le)
  rcases List.prefix_or_prefix_of_prefix hu hv with huv | hvu
  · exact step huv hv ha ea ⟨_,hb⟩
  · exact (step hvu hu hb eb ⟨_,ha⟩).symm

noncomputable def totalize (t : Tree) : TLCA16.Tree where
  label w := Classical.choose (seen_exists t w)
  bot u v h := by
    have k := Classical.choose_spec (seen_exists t u)
    rw [h] at k
    obtain ⟨x,hx,hn,_⟩ := k
    exact seen_unique (Classical.choose_spec (seen_exists t _))
      ⟨x, List.prefix_append_of_prefix hx, hn, by simp⟩
  top u v h := by
    have k := Classical.choose_spec (seen_exists t u)
    rw [h] at k
    obtain ⟨x,hx,hn,_⟩ := k
    exact seen_unique (Classical.choose_spec (seen_exists t _))
      ⟨x, List.prefix_append_of_prefix hx, hn, by simp⟩

theorem actual {t : Tree} {w l} (h : t.node w l) : (totalize t).label w = l :=
  seen_unique (Classical.choose_spec (seen_exists t _)) ⟨w, List.prefix_rfl, h, fun _ => rfl⟩

theorem actual_product (t : Tree) (w : Word) :
    (totalize t).label w = .prod ↔ t.node w .prod := by
  refine ⟨fun h => ?_, actual⟩
  have hs : Seen t w .prod := h ▸ (show Seen t w ((totalize t).label w) from
    Classical.choose_spec (seen_exists t w))
  obtain ⟨u, _, hu, he⟩ := hs
  exact he rfl ▸ hu

/-- Keep the root and the children of product observations. -/
def kept (T : TLCA16.Tree) (w : Word) :=
  w = [] ∨ T.label (w.take (w.length - 1)) = .prod

theorem keep_product {T : TLCA16.Tree} {w} (h : T.label w = .prod) : kept T w := by
  right
  let u := w.take (w.length - 1)
  let v := w.drop (w.length - 1)
  have e : u ++ v = w := List.take_append_drop _ _
  change T.label u = _
  cases h' : T.label u with
  | prod => rfl
  | bot => have := T.bot u v h'; rw [e, h] at this; contradiction
  | top => have := T.top u v h'; rw [e, h] at this; contradiction

def prune (T : TLCA16.Tree) : Tree where
  node w l := kept T w ∧ T.label w = l
  unique h k := h.2.symm.trans k.2
  root := ⟨_, .inl rfl, rfl⟩
  child w a := by
    have h : kept T (w ++ [a]) ↔ T.label w = .prod := by simp [kept]
    exact ⟨fun ⟨_, k, _⟩ => ⟨keep_product (h.mp k), h.mp k⟩,
           fun p => ⟨_, h.mpr p.2, rfl⟩⟩

theorem tree_ext {s t : Tree} (e : s.node = t.node) : s = t := by
  cases s; cases t; cases e; rfl

theorem label_ext {S T : TLCA16.Tree} (e : S.label = T.label) : S = T := by
  cases S; cases T; cases e; rfl

theorem prune_totalize (t : Tree) : prune (totalize t) = t := by
  have hd (w : Word) : kept (totalize t) w ↔ domain t w := by
    suffices ∀ v : Word, kept (totalize t) v.reverse ↔ domain t v.reverse by
      simpa using this w.reverse
    intro v
    cases v with
    | nil => exact ⟨fun _ => t.root, fun _ => .inl rfl⟩
    | cons a v => simp [kept, domain, t.child, actual_product]
  have he : (prune (totalize t)).node = t.node := by
    funext w l
    apply propext
    constructor
    · rintro ⟨hk,hl⟩
      obtain ⟨k,hk⟩ := (hd w).mp hk
      exact (actual hk).symm.trans hl ▸ hk
    · intro h
      exact ⟨(hd w).mpr ⟨_,h⟩, actual h⟩
  exact tree_ext he

/-- The persistent extension is uniquely determined by actual nodes. -/
theorem agrees {t : Tree} {T : TLCA16.Tree}
    (h : ∀ w l, t.node w l → T.label w = l) : totalize t = T := by
  have he : (totalize t).label = T.label := by
    funext w
    have hs : Seen t w ((totalize t).label w) := Classical.choose_spec (seen_exists t w)
    obtain ⟨u, ⟨v,rfl⟩, hn, hp⟩ := hs
    symm
    generalize e : (totalize t).label (u ++ v) = l at *
    cases l with
    | bot => exact T.bot u v (h _ _ hn)
    | top => exact T.top u v (h _ _ hn)
    | prod => exact (congrArg T.label (hp rfl)).symm.trans (h _ _ hn)
  exact label_ext he

theorem totalize_prune (T : TLCA16.Tree) : totalize (prune T) = T :=
  agrees fun _ _ h => h.2

/- Constructors and the order are defined on the partial graphs themselves. -/
def leaf (l : Label) (hl : l ≠ .prod) : Tree where
  node w k := w = [] ∧ k = l
  unique h k := h.2.trans k.2.symm
  root := ⟨l, rfl, rfl⟩
  child w a := by simp [Ne.symm hl]

def product (x y : Tree) : Tree where
  node
    | [], l => l = .prod
    | false :: w, l => x.node w l
    | true :: w, l => y.node w l
  unique := by
    intro w a b h k
    match w with
    | [] => exact h.trans k.symm
    | false :: _ => exact x.unique h k
    | true :: _ => exact y.unique h k
  root := ⟨_, rfl⟩
  child w a := by
    match w with
    | [] => cases a
            · exact ⟨fun _ => rfl, fun _ => x.root⟩
            · exact ⟨fun _ => rfl, fun _ => y.root⟩
    | false :: v => exact x.child v a
    | true :: v => exact y.child v a

theorem totalize_leaf (l : Label) (h) : totalize (leaf l h) = TLCA16.leaf l :=
  agrees fun _ _ hn => hn.2.symm

theorem totalize_product (x y : Tree) :
    totalize (product x y) = TLCA16.product (totalize x) (totalize y) := by
  apply agrees
  intro w l hn
  match w with
  | [] => exact hn.symm
  | false :: _ => exact actual hn
  | true :: _ => exact actual hn

theorem prune_product (X Y : TLCA16.Tree) :
    prune (TLCA16.product X Y) = product (prune X) (prune Y) := by
  rw [← prune_totalize (product _ _), totalize_product, totalize_prune, totalize_prune]

def RootRule (R : Tree → Tree → Prop) : Prop :=
  ∀ s t, R s t → s.node [] .bot ∨ t.node [] .top ∨
    ∃ l r u v, s = product l r ∧ t = product u v ∧ R l u ∧ R r v

def Below (s t : Tree) : Prop := ∃ R, RootRule R ∧ R s t

theorem split {T : TLCA16.Tree} (h : T.label [] = .prod) :
    prune T = product (prune (TLCA16.branch T false)) (prune (TLCA16.branch T true)) := by
  rw [← prune_product]
  apply congrArg prune
  apply label_ext
  funext w
  match w with
  | [] => exact h
  | false :: _ | true :: _ => rfl

/-- Push a post-fixed relation forward, then pull one back by pruning. -/
theorem below_iff (s t : Tree) :
    Below s t ↔ TLCA16.Below (totalize s) (totalize t) := by
  constructor
  · rintro ⟨R, hr, h⟩
    refine ⟨fun X Y => R (prune X) (prune Y), ?_, by simpa only [prune_totalize]⟩
    intro X Y hxy
    rcases hr _ _ hxy with hx | hy | ⟨l,r,u,v,hx,hy,hl,hr'⟩
    · exact .inl hx.2
    · exact .inr (.inl hy.2)
    · have hx' := congrArg totalize hx
      have hy' := congrArg totalize hy
      rw [totalize_prune, totalize_product] at hx' hy'
      rw [hx', hy']
      refine .inr (.inr ⟨rfl, rfl, ?_⟩)
      intro a
      cases a
      · change R (prune (totalize l)) (prune (totalize u))
        simpa only [prune_totalize]
      · change R (prune (totalize r)) (prune (totalize v))
        simpa only [prune_totalize]
  · rintro ⟨R, hr, h⟩
    refine ⟨fun x y => R (totalize x) (totalize y), ?_, h⟩
    intro x y hxy
    rcases hr _ _ hxy with hx | hy | ⟨hx,hy,hc⟩
    · left
      rw [← prune_totalize x]
      exact ⟨.inl rfl,hx⟩
    · right; left
      rw [← prune_totalize y]
      exact ⟨.inl rfl,hy⟩
    · right; right
      refine ⟨_,_,_,_, (prune_totalize x).symm.trans (split hx),
        (prune_totalize y).symm.trans (split hy), ?_, ?_⟩
      · simpa only [totalize_prune] using hc false
      · simpa only [totalize_prune] using hc true

theorem prune_below_iff (X Y : TLCA16.Tree) :
    Below (prune X) (prune Y) ↔ TLCA16.Below X Y := by
  rw [below_iff, totalize_prune, totalize_prune]

/- The two forms of Lemma 14.1. -/
noncomputable def P (t : Tree) := TLCA16.positive (totalize t)
noncomputable def Q (t : Tree) := TLCA16.negative (totalize t)
def H (t : Tree) (w : Word) := (totalize t).label w = .top

def RightIdeal (A : Word → Prop) := ∀ u v, A u → A (u ++ v)

theorem observations (t : Tree) :
    RightIdeal (H t) ∧ (∀ w, H t w → (P t).nodes w) ∧
    (∀ w, (Q t).nodes w ↔ ¬ H t w) ∧ (∀ w, (P t).nodes w ∨ (Q t).nodes w) := by
  refine ⟨(totalize t).top, ?_, fun _ => Iff.rfl, TLCA16.cover _⟩
  intro w h e
  exact Label.noConfusion (h.symm.trans e)

theorem below_pq (s t : Tree) : Below s t ↔
    TreeSemantics.Below (P s) (P t) ∧ TreeSemantics.Below (Q t) (Q s) := by
  have bits (a b : Label) : TLCA16.Ordered a b ↔
      (a ≠ .bot → b ≠ .bot) ∧ (b ≠ .top → a ≠ .top) := by
    cases a <;> cases b <;> simp [TLCA16.Ordered]
  simp only [below_iff, TLCA16.below_iff, bits, forall_and, TreeSemantics.Below,
    P, Q, TLCA16.positive, TLCA16.negative]

theorem below_ph (s t : Tree) : Below s t ↔
    TreeSemantics.Below (P s) (P t) ∧ ∀ w, H s w → H t w := by
  rw [below_pq]
  apply and_congr_right
  intro _
  exact ⟨fun h w hs => Classical.byContradiction fun ht => h w ht hs,
         fun h w ht hs => ht (h w hs)⟩

theorem antisymm {s t : Tree} (h : Below s t) (k : Below t s) : s = t := by
  have e : totalize s = totalize t := by
    apply label_ext
    funext w
    have a := (TLCA16.below_iff _ _).mp ((below_iff _ _).mp h) w
    have b := (TLCA16.below_iff _ _).mp ((below_iff _ _).mp k) w
    revert a b
    cases (totalize s).label w <;> cases (totalize t).label w <;> simp [TLCA16.Ordered]
  rw [← prune_totalize s, e, prune_totalize]

theorem realize_pq (A B : TreeSemantics.Tree) (cover : ∀ w, A.nodes w ∨ B.nodes w) :
    ∃ t, P t = A ∧ Q t = B ∧ ∀ u, P u = A → Q u = B → u = t := by
  obtain ⟨T,hp,hq⟩ := TLCA16.realize A B cover
  let t := prune T
  have p : P t = A := by rw [P, show t = prune T from rfl, totalize_prune, hp]
  have q : Q t = B := by rw [Q, show t = prune T from rfl, totalize_prune, hq]
  refine ⟨t,p,q,fun u hu hv => ?_⟩
  apply antisymm <;> rw [below_pq,hu,hv,p,q] <;> exact ⟨fun _ h => h,fun _ h => h⟩

theorem realize_ph (A : TreeSemantics.Tree) (B : Word → Prop)
    (ideal : RightIdeal B) (sub : ∀ w, B w → A.nodes w) :
    ∃ t, P t = A ∧ H t = B ∧ ∀ u, P u = A → H u = B → u = t := by
  let C : TreeSemantics.Tree := ⟨fun w => ¬ B w, fun u v h b => h (ideal u v b)⟩
  have cover (w) : A.nodes w ∨ C.nodes w := (Classical.em (B w)).imp (sub w) id
  obtain ⟨t,p,q,_⟩ := realize_pq A C cover
  have h : H t = B := by
    funext w
    apply propext
    have he := (observations t).2.2.1 w
    rw [q] at he
    exact ⟨fun ht => Classical.byContradiction fun hb => he.mp hb ht,
      fun hb => Classical.byContradiction fun ht => he.mpr ht hb⟩
  refine ⟨t,p,h,fun u hu hv => ?_⟩
  apply antisymm <;> rw [below_ph,hu,hv,p,h] <;> exact ⟨fun _ x => x,fun _ x => x⟩

/- The same valuation is used for both sides of every premise and the query. -/
variable {n : Nat}

def eval (ρ : Fin n → Tree) : Expr n → Tree
  | .var x => ρ x
  | .bot => leaf .bot (by intro h; cases h)
  | .top => leaf .top (by intro h; cases h)
  | .prod l r => product (eval ρ l) (eval ρ r)

def Models (G : Input n) (ρ : Fin n → Tree) : Prop :=
  ∀ c ∈ G, Below (eval ρ c.1) (eval ρ c.2)

def Entails (G : Input n) (s t : Expr n) : Prop :=
  ∀ ρ, Models G ρ → Below (eval ρ s) (eval ρ t)

theorem totalize_eval (ρ : Fin n → Tree) (e : Expr n) :
    totalize (eval ρ e) = TLCA16.eval (totalize ∘ ρ) e := by
  induction e with
  | var => rfl
  | bot | top => exact totalize_leaf _ _
  | prod l r hl hr => rw [eval, totalize_product, hl, hr, TLCA16.eval]

theorem prune_eval (ρ : Fin n → TLCA16.Tree) (e : Expr n) :
    prune (TLCA16.eval ρ e) = eval (prune ∘ ρ) e := by
  have h : totalize ∘ (prune ∘ ρ) = ρ := funext fun _ => totalize_prune _
  rw [← prune_totalize (eval _ _), totalize_eval, h]

theorem models_iff (G : Input n) (ρ : Fin n → Tree) :
    Models G ρ ↔ ∀ c ∈ G, TLCA16.Below (TLCA16.eval (totalize ∘ ρ) c.1)
      (TLCA16.eval (totalize ∘ ρ) c.2) := by
  simp only [Models, below_iff, totalize_eval]

theorem entails_iff (G : Input n) (s t : Expr n) :
    Entails G s t ↔ TLCA16.Entails G s t := by
  constructor
  · intro h ρ hm
    apply (prune_below_iff _ _).mp
    rw [prune_eval, prune_eval]
    apply h
    intro c hc
    rw [← prune_eval, ← prune_eval, prune_below_iff]
    exact hm c hc
  · intro h ρ hm
    rw [below_iff, totalize_eval, totalize_eval]
    exact h _ ((models_iff G ρ).mp hm)

/-- Theorem 14.4 on actual partial trees, with no satisfiability premise. -/
theorem entailsCheck_correct (G : Input n) (s t : Expr n) :
    ExplicitTopDecision.entailsCheck G s t = true ↔ Entails G s t :=
  (TLCA16.entailsCheck_correct G s t).trans (entails_iff G s t).symm

/-- A finite top-free query, including its premises. -/
structure Query (m : Nat) where
  premises : ExpressionNormalization.Input m
  left : ExpressionNormalization.Expr m
  right : ExpressionNormalization.Expr m

def ask (q : Query n) : Bool :=
  EntailmentFast.entailsCheck q.premises q.left q.right

open ExplicitTopDecision (compile project)

/-- Two inconsistency tests and the two projected comparisons. -/
def questions (G : Input n) (s t : Expr n) : List (Query (n+1)) :=
  let q (neg : Bool) (a b : Expr n) : Query (n+1) :=
    ⟨compile G neg, project neg a, project neg b⟩
  [q false (.prod .bot .bot) .bot, q true (.prod .top .top) .top,
   q false s t, q true t s]

def combine : List Bool → Bool
  | [a,b,c,d] => a || b || (c && d)
  | _ => false

/-- A nonadaptive reduction. The original Boolean can short-circuit. -/
theorem four_calls (G : Input n) (s t : Expr n) :
    (questions G s t).length = 4 ∧
    combine ((questions G s t).map ask) = ExplicitTopDecision.entailsCheck G s t ∧
    (combine ((questions G s t).map ask) = true ↔ Entails G s t) :=
  ⟨rfl, rfl, entailsCheck_correct G s t⟩

end Subtail.PaperTrees
