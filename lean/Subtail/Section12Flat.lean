import Subtail.Section12Upper

/-! Flat target names use a protected delimiter. A prefix opcode fixes
the exact number of fields (two or three). -/
namespace Subtail.Section12.Upper

private theorem field {x y : Tape} (hx : Sym.delim ∉ x) (hy : Sym.delim ∉ y)
    {u v : Tape} (h : x ++ .delim :: u = y ++ .delim :: v) : x = y ∧ u = v := by
  induction x generalizing y with
  | nil =>
    cases y with
    | nil => simpa using h
    | cons b ys => simp at h hy; exact False.elim (hy.1 h.1)
  | cons a xs ih =>
    simp at hx
    cases y with
    | nil => simp at h; exact False.elim (hx.1 h.1.symm)
    | cons b ys =>
      simp at h hy
      obtain ⟨e,f⟩ := ih hx.2 hy.2 h.2
      exact ⟨by rw [h.1,e],f⟩

@[simp] theorem read_name (x y : Name) (u v : Tape) :
    writeName x ++ u = writeName y ++ v ↔ x = y ∧ u = v := by
  constructor
  · intro h
    simp [writeName] at h
    obtain ⟨e,f⟩ := field x.property y.property h
    exact ⟨Subtype.ext e,f⟩
  · rintro ⟨rfl,rfl⟩; rfl

private def print (g : List Atom) (x y : Name) :=
  g.flatMap writeAtom ++ [.ask] ++ writeName x ++ writeName y

private theorem parse {g f : List Atom} {x y u v : Name}
    (h : print g x y = print f u v) : g = f ∧ x = u ∧ y = v := by
  have last (a b : Name) : writeName a = writeName b ↔ a = b := by
    simp only [writeName, List.append_cancel_right_eq]
    exact ⟨Subtype.ext,congrArg Subtype.val⟩
  induction g generalizing f with
  | nil =>
    cases f with
    | nil => simpa [print,last] using h
    | cons a t => cases a <;> simp [print,writeAtom] at h
  | cons a g ih =>
    cases f with
    | nil => cases a <;> simp [print,writeAtom] at h
    | cons b f =>
      cases a <;> cases b <;> simp [print,writeAtom] at h
      · obtain ⟨ha,hb,k⟩ := h
        obtain ⟨rfl,rfl,rfl⟩ := ih (f := f) (by simpa [print] using k)
        simp [ha,hb]
      · obtain ⟨ha,hb,hc,k⟩ := h
        obtain ⟨rfl,rfl,rfl⟩ := ih (f := f) (by simpa [print] using k)
        simp [ha,hb,hc]

theorem flat_injective : Function.Injective restricted.code := by
  change Function.Injective (fun a : Flat => print a.constraints a.lhs a.rhs)
  rintro ⟨g,x,y⟩ ⟨f,u,v⟩ e
  obtain ⟨rfl,rfl,rfl⟩ := parse (g := g) (f := f) (x := x) (y := y) (u := u) (v := v) e
  rfl

end Subtail.Section12.Upper
