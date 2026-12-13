import Subtail.FPRecoverGraph

/-! Combinatorial bounds for the exact suffix-class graph.  The semantic
development keeps this lemma separate from the graph implementation. -/
namespace Subtail.FP.Trim

private theorem nodup_map_of_injective {X Y : Type} {xs : List X}
    (hn : xs.Nodup) (f : X → Y) (hf : Function.Injective f) :
    (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map]
    rw [List.nodup_cons] at hn ⊢
    constructor
    · intro h
      obtain ⟨y,hy,e⟩ := List.mem_map.mp h
      exact hn.1 ((hf e) ▸ hy)
    · exact ih hn.2

private theorem sum_const (n : Nat) (xs : List α) :
    (xs.map (fun _ => n)).sum = xs.length * n := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map, List.sum_cons, List.length_cons]
    rw [ih]
    simp [Nat.succ_mul, Nat.add_comm]

private theorem length_product (as : List α) (bs : List β) (cs : List γ) :
    (as.flatMap fun a => bs.flatMap fun b => cs.map fun c => (a,b,c)).length =
      as.length * bs.length * cs.length := by
  induction as with
  | nil => simp
  | cons a as ih =>
    simp only [List.flatMap_cons, List.length_append]
    have hbs :
        (bs.flatMap fun b => cs.map fun c => (a,b,c)).length =
          bs.length * cs.length := by
      simp only [List.length_flatMap, List.length_map]
      rw [sum_const]
    rw [hbs, ih]
    simp only [List.length_cons]
    simp [Nat.add_mul, Nat.mul_assoc, Nat.add_comm]

theorem length_le_key_profile_root
    {X K P R : Type}
    {xs : List X} {ks : List K} {ps : List P} {rs : List R}
    (hn : xs.Nodup) (key : X → K) (profile : X → P)
    (root' : X → R)
    (hk : ∀ x ∈ xs, key x ∈ ks)
    (hp : ∀ x ∈ xs, profile x ∈ ps)
    (hr : ∀ x ∈ xs, root' x ∈ rs)
    (hi : Function.Injective (fun x => (key x, profile x, root' x))) :
    xs.length ≤ ks.length * ps.length * rs.length := by
  let code : X → K × P × R := fun x => (key x, profile x, root' x)
  have hnd : (xs.map code).Nodup := nodup_map_of_injective hn code hi
  let all := ks.flatMap fun k => ps.flatMap fun p => rs.map fun r => (k,p,r)
  have hsub : xs.map code ⊆ all := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
    exact List.mem_flatMap.mpr ⟨key x,hk x hx,
      List.mem_flatMap.mpr ⟨profile x,hp x hx,
        List.mem_map.mpr ⟨root' x,hr x hx,rfl⟩⟩⟩
  have hle := List.Nodup.length_le_of_subset hnd hsub
  have hall : all.length = ks.length * ps.length * rs.length := by
    exact length_product ks ps rs
  simpa [List.length_map, hall] using hle

theorem tables_length {A E : Type} [EnumF A] [EnumF E] [Dom E] (xs : List A) :
    (tables (E := E) xs).length = (EnumF.all (D := E)).length ^ xs.length := by
  induction xs with
  | nil => simp [tables]
  | cons a xs ih =>
    simp only [tables, List.length_flatMap, List.length_map]
    simp only [List.length_cons]
    rw [sum_const, ih]
    simp [Nat.pow_succ, Nat.mul_comm]

end Subtail.FP.Trim
