import Subtail.FPRecoverEval

/-! Control for the effect of row reuse. Use the same worklist, cached
cuts, exact classes and final thinning, rebuilding all columns per request.
Materialize each pair once per edge and input. -/
namespace Subtail.FP.Control
open Sparse RankQuery RankQueryFinishTrace Recover
variable {k : Nat} {D : Type} [Dom D] [EnumF D]
variable (I : Instance k) (T : Test k D) (B : Reference k) (a : Bool) (S : List D)

def save (key : Key B) (t : Table S) : Node B S :=
  let cells := List.ofFn t
  (key,fun j => (cells[j.val]?).getD Dom.bot)

omit [EnumF D] in
theorem save_eq (key : Key B) (t : Table S) : save B S key t = (key,t) := by
  refine Prod.ext rfl ?_
  funext j
  simp [save]

def rebuild (v : Ix S → Pos B → D) : Graph B S :=
  let roots := EnumF.all.flatMap fun q =>
    if clear I (oldColour I B (endpoint B)) q then
      [save B S (endpoint B,q) (last I T B a S v (endpoint B) q)] else []
  let next := fun w : Node B S =>
    (moves I B w.1).map fun (b,i,q) =>
      (b,save B S (i,q) (more I T B a S v i q b w.2))
  (roots,Recover.walk next [] roots)

def graph (c : Nest.Memo I T B a S) :=
  rebuild I T B a S (fun j => Recover.readCut B (c.val[j.val]?.getD []))

theorem graph_eq (c : Nest.Memo I T B a S) : graph I T B a S c = model I T B a S := by
  have eq : (fun j : Ix S => Recover.readCut B (c.val[j.val]?.getD [])) = cuts I T B a S := by
    funext j
    rw [c.property]
    simp
    exact Recover.readCut_eq I T B a (S.get j)
  unfold graph
  rw [eq]
  simp only [rebuild,save_eq]
  rfl

def view (c : Nest.Memo I T B a S) :=
  Max.thin true (entries I B a S (graph I T B a S c))

def run := Nest.refineRows (view I T B a) (Nest.addLeaf I T B a) [] ⟨[],rfl⟩

def check := (EnumF.all.flatMap fun bit => (run I T B bit).1).any T.ok

end Subtail.FP.Control
