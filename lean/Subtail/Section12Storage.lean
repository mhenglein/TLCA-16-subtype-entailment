import Subtail.Section12Table

/-! A machine cannot use its output expression to perform an unbounded
calculation. Bound all temporary copies, even before reclaiming old words. -/
namespace Subtail.Section12

def width : Piece → Nat
  | .lit w => w.length
  | _ => 1

def slots (p : Template) := (p.map width).sum

theorem fill_bound (s : Store) (p : Template) :
    (fill s p).length ≤ slots p * (charge s + 1) := by
  induction p with
  | nil => simp [fill]
  | cons piece p ih =>
    have one : (expand s piece).length ≤ width piece * (charge s + 1) := by
      have h := top_cost s
      cases piece with
      | lit w => simp [expand,width,Nat.mul_add]
      | _ => simp [expand,width]; omega
    change (expand s piece ++ fill s p).length ≤ (width piece + slots p) * (charge s + 1)
    rw [List.length_append,Nat.add_mul]
    exact Nat.add_le_add one ih

def cells (ps : List Template) := (ps.map fun p => slots p + 1).sum

theorem stack_bound (s : Store) (ps : List Template) :
    charge (ps.map (fill s)) ≤ cells ps * (charge s + 1) := by
  induction ps with
  | nil => simp [charge]
  | cons p ps ih =>
    change (fill s p).length + 1 + charge (ps.map (fill s)) ≤
      (slots p + 1 + cells ps) * (charge s + 1)
    rw [Nat.add_mul,Nat.succ_mul]
    exact Nat.add_le_add (Nat.add_le_add (fill_bound s p) (by omega)) ih

def scratch (s : Store) (d : Edit) (out : Template) :=
  charge s + charge (d.push.map (fill s)) + (fill s out).length

theorem buffers (s : Store) (d : Edit) (out : Template) :
    scratch s d out ≤ (1 + cells d.push + slots out) * (charge s + 1) := by
  unfold scratch
  rw [Nat.add_mul,Nat.add_mul,Nat.one_mul]
  exact Nat.add_le_add (Nat.add_le_add (by omega) (stack_bound s d.push)) (fill_bound s out)

private theorem maximum {A : Type} (f : A → Nat) (l : List A) :
    ∃ b, ∀ a ∈ l, f a ≤ b := by
  induction l with
  | nil => exact ⟨0,by simp⟩
  | cons a l ih =>
    obtain ⟨b,h⟩ := ih
    refine ⟨f a + b,fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · omega
    · have := h x hx; omega

/-- One constant per finite controller suffices for every transition.
Use id for materialized outputs, or a single literal for logspace output.
The input head and the write-only output stream are separate tapes. -/
theorem fixed_overhead {E} (m : Machine E) (lit : E → Template) :
    ∃ c : Nat, ∀ q v i, m.step q v = some i → ∀ s : Store,
      scratch s i.update (lit i.emit) ≤ c * (charge s + 1) := by
  obtain ⟨qs,hq⟩ := m.finite
  obtain ⟨vs,hv⟩ := views
  let cost (k : m.Q × View) := match m.step k.1 k.2 with
    | none => 0
    | some i => 1 + cells i.update.push + slots (lit i.emit)
  obtain ⟨b,h⟩ := maximum cost (qs.flatMap fun q => vs.map fun v => (q,v))
  refine ⟨b,fun q v i e s => ?_⟩
  have bound := h (q,v) (List.mem_flatMap.mpr ⟨q,hq _,List.mem_map.mpr ⟨v,hv _,rfl⟩⟩)
  simp only [cost,e] at bound
  exact Nat.le_trans (buffers _ _ _) (Nat.mul_le_mul_right _ bound)

end Subtail.Section12
