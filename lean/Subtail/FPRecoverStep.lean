import Subtail.FPRecoverGraph

/-! Refine a stored graph by a single cut. The new column is evaluated
eagerly. All remaining columns are taken from the cached edge target. -/
namespace Subtail.FP.Recover
open Sparse RankQuery RankQueryFinishTrace
variable {k : Nat} {D : Type} [Dom D] [EnumF D]
variable (I : Instance k) (T : Test k D) (B : Reference k) (a : Bool) (S : List D) (x : D)

def project (v : Node B (x::S)) : Node B S := (v.1,fun j => v.2 j.succ)

def attach (v : Node B S) (y : D × D) : Node B (x::S) :=
  (v.1,Fin.cases (motive := fun _ => D × D) y v.2)

def extendStop (z : Pos B → D) (v : Node B S) : Node B (x::S) :=
  attach B S x v (last I T B a [x] (fun _ => z) v.1.1 v.1.2 0)

def extendArc (z : Pos B → D) (child : D × D) (e : Bool × Node B S) :
    Bool × Node B (x::S) :=
  (e.1,attach B S x e.2
    (more I T B a [x] (fun _ => z) e.2.1.1 e.2.1.2 e.1 (fun _ => child) 0))

def extend (g : Graph B S) (z : Pos B → D) (v : Node B (x::S)) : Arcs (Node B (x::S)) :=
  let es := (lookup g.2 (project B S x v)).getD []
  es.map (extendArc I T B a S x z (v.2 0))

abbrev cut := base T a (prefixGraph I B) x

theorem stops_extend :
    (stops I T B a S).map (extendStop I T B a S x (cut I T B a x)) =
      stops I T B a (x::S) := by
  unfold stops
  rw [List.map_flatMap]
  apply congrArg (fun f => (EnumF.all (D := Fin k)).flatMap f)
  funext q
  split
  · simp only [List.map_cons,List.map_nil,List.cons.injEq,and_true]
    refine Prod.ext rfl ?_
    funext j
    cases j using Fin.cases <;> rfl
  · rfl

theorem arcs_extend (v : Node B (x::S)) (hv : Real I T B a (x::S) v) :
    arcs I T B a (x::S) v =
      extend I T B a S x (model I T B a S) (cut I T B a x) v := by
  have hit : project B S x v ∈ nodes B S (model I T B a S) := by
    obtain ⟨i,q,r,ht,rfl⟩ := hv
    exact present I T B a S ht
  unfold extend
  rw [read_generated _ (recorded I T B a S) _ hit]
  simp only [Option.getD_some,arcs,List.map_map]
  apply congrArg (fun f => (moves I B v.1).map f)
  funext e
  obtain ⟨b,i,q⟩ := e
  refine Prod.ext rfl ?_
  refine Prod.ext rfl ?_
  funext j
  cases j using Fin.cases <;> rfl

def readCut (data : List D) (i : Pos B) : D := (data[i.val]?).getD Dom.bot

theorem readCut_eq : readCut B (Max.oldSolution I T B (a,x)) = cut I T B a x := by
  funext i
  have solved := (settle (baseStep T a (prefixGraph I B) x)
    (base_mono _ _ _ _) 0 (Nat.zero_le _)).property
  simp [readCut,Max.oldSolution,cut,base,solved]
  erw [dif_pos i.isLt]
  rfl

def refineGraph (g : Graph B S) : Graph B (x::S) :=
  -- Materialize before partial application. A function returning a function
  -- can otherwise recompute the entire cut at every lookup.
  let data := Max.oldSolution I T B (a,x)
  let z := readCut B data
  let roots := g.1.map (extendStop I T B a S x z)
  (roots,walk (extend I T B a S x g z) [] roots)

/-- Exact agreement, including edges, with rebuilding on the larger sample. -/
theorem refine_eq :
    refineGraph I T B a S x (model I T B a S) = model I T B a (x::S) := by
  unfold refineGraph
  dsimp only
  rw [readCut_eq]
  change ((stops I T B a S).map _,walk _ [] ((stops I T B a S).map _)) = _
  rw [stops_extend]
  refine Prod.ext rfl ?_
  symm
  apply walk_congr _ _ _ (arc_real I T B a (x::S)) (arcs_extend I T B a S x)
  intro v hv
  obtain ⟨q,hc,rfl⟩ := (stop_iff I T B a (x::S) v).mp hv
  exact ⟨_,_,_,.last hc,rfl⟩

/-- A single old class really splits when a new input separates two paths.
Both refined vertices occur, even when their old class was dominated. -/
theorem split_class {i : Pos B} {q : Fin k} {r s : List (Bool × Fin k)}
    (hr : Tail I B i q r) (hs : Tail I B i q s)
    (same : vertex I T B a S i q r = vertex I T B a S i q s)
    (diff : let f := pair I T B a i q r
            let g := pair I T B a i q s
            (f.1 x,f.2 x) ≠ (g.1 x,g.2 x)) :
    let vs := nodes B (x::S) (refineGraph I T B a S x (model I T B a S))
    let u := vertex I T B a (x::S) i q r
    let v := vertex I T B a (x::S) i q s
    u ∈ vs ∧ v ∈ vs ∧ project B S x u = project B S x v ∧ u ≠ v := by
  rw [refine_eq]
  exact ⟨present I T B a _ hr,present I T B a _ hs,same,
    fun h => diff (congrArg (fun w : Node B (x::S) => w.2 0) h)⟩

end Subtail.FP.Recover
