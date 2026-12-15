import Subtail.Section12Machine

/-! Two resource lemmas for finite control. A filter on a logspace
machine's output uses no extra work words. A single pass allocating at
most two cells per input symbol has a quadratic materialization bound. -/
namespace Subtail.Section12

structure Filter where
  Q : Type
  finite : ∃ qs : List Q, ∀ q, q ∈ qs
  start : Q
  step : Q → Sym → Q × Tape

namespace Filter

def feed (F : Filter) (q : F.Q) : Tape → F.Q × Tape
  | [] => (q, [])
  | a :: w =>
    let t := F.step q a
    let u := feed F t.1 w
    (u.1, t.2 ++ u.2)

theorem feed_append (F : Filter) (q : F.Q) (u v : Tape) :
    F.feed q (u ++ v) =
      ((F.feed (F.feed q u).1 v).1, (F.feed q u).2 ++ (F.feed (F.feed q u).1 v).2) := by
  induction u generalizing q with
  | nil => simp [feed]
  | cons a u ih => simp [feed, ih, List.append_assoc]

def post (F : Filter) (M : Machine Tape) : Machine Tape where
  Q := M.Q × F.Q
  finite := by
    obtain ⟨l,hl⟩ := M.finite
    obtain ⟨r,hr⟩ := F.finite
    exact ⟨l.flatMap (fun a => r.map (fun b => (a,b))), fun ⟨a,b⟩ =>
      List.mem_flatMap.mpr ⟨a,hl a,List.mem_map.mpr ⟨b,hr b,rfl⟩⟩⟩
  start := (M.start,F.start)
  step q v := (M.step q.1 v).map fun i =>
    let t := F.feed q.2 i.emit
    ⟨(i.next,t.1),i.dir,i.update,t.2⟩

theorem post_run (F : Filter) {M : Machine Tape} {k q h s y}
    (r : Run M (fun _ w => w) k q h s y) (a : F.Q) :
    Run (F.post M) (fun _ w => w) k (q,a) h s (F.feed a y).2 := by
  induction r generalizing a with
  | halt space last =>
    exact .halt space (by simp [post,last])
  | next space i st _ ih =>
    rw [feed_append]
    exact .next space ⟨(i.next,(F.feed a i.emit).1),i.dir,i.update,(F.feed a i.emit).2⟩
      (by simp [post,st]) (ih _)

theorem post_writes (F : Filter) {M k x y} (r : Writes M k x y) :
    Writes (F.post M) k x (F.feed F.start y).2 := F.post_run r _

theorem transfer {P R : Problem} (F : Filter) (map : P.Data → R.Data)
    (b : Nat) (bound : ∀ w, (F.feed F.start w).2.length ≤ b * w.length)
    (code : ∀ a, (F.feed F.start (P.code a)).2 = R.code (map a))
    (correct : ∀ a, P.yes a ↔ R.yes (map a)) (h : Hard P) : Hard R := by
  intro L hL
  obtain ⟨M,c,p,hp,r⟩ := h L hL
  refine ⟨F.post M,c,_,Poly.mul (.const b) hp,fun x => ?_⟩
  obtain ⟨a,e,le,ha⟩ := r x
  have len := Nat.le_trans (bound (P.code a)) (Nat.mul_le_mul_left b le)
  exact ⟨map a, code a ▸ F.post_writes e, code a ▸ len, ha.trans (correct a)⟩

end Filter

abbrev Rules := Sym → Edit × Template

def scan (f : Rules) (s : Store) : Tape → Store × Tape
  | [] => (s, [])
  | a :: w =>
    let t := scan f (edit (f a).1 s) w
    (t.1, fill s (f a).2 ++ t.2)

theorem scan_append (f : Rules) (s : Store) (u v : Tape) :
    scan f s (u ++ v) =
      ((scan f (scan f s u).1 v).1, (scan f s u).2 ++ (scan f (scan f s u).1 v).2) := by
  induction u generalizing s with
  | nil => simp [scan]
  | cons a u ih => simp [scan, ih, List.append_assoc]

def scanner (f : Rules) : Machine Template where
  Q := Unit
  finite := ⟨[()], fun _ => List.mem_cons_self⟩
  start := ()
  step _ v := v.symbol.map fun a => ⟨(), .right, (f a).1, (f a).2⟩

structure LinearPass (f : Rules) (c : Nat) : Prop where
  growth : ∀ a s, charge (edit (f a).1 s) ≤ charge s + 2
  copying : ∀ a s, (fill s (f a).2).length ≤ c * (charge s + 1)

namespace LinearPass
variable {f : Rules} {c : Nat}

theorem run (p : LinearPass f c) (s : Store) (l w : Tape) {k : Nat}
    (h : charge s + 2 * w.length ≤ k) :
    Run (scanner f) fill k () ⟨l,w⟩ s (scan f s w).2 := by
  induction w generalizing s l with
  | nil => exact .halt (by simpa using h) rfl
  | cons a w ih =>
    simp only [List.length_cons] at h
    exact .next (by omega) ⟨(),.right,(f a).1,(f a).2⟩ rfl
      (ih (edit (f a).1 s) (a :: l) (by have := p.growth a s; omega))

/-- Sum of the store sizes scanned (plus one per transition). -/
def volume (f : Rules) (s : Store) : Tape → Nat
  | [] => 0
  | a :: w => charge s + 1 + volume f (edit (f a).1 s) w

theorem cost (p : LinearPass f c) (s : Store) (w : Tape) {k}
    (h : charge s + 2 * w.length ≤ k) :
    volume f s w ≤ (k + 1) * w.length ∧
    (scan f s w).2.length ≤ c * volume f s w := by
  induction w generalizing s with
  | nil => simp [volume,scan]
  | cons a w ih =>
    simp only [List.length_cons] at h
    obtain ⟨l,r⟩ := ih (edit (f a).1 s) (by have := p.growth a s; omega)
    simp only [List.length_cons, volume, scan, List.length_append]
    constructor
    · rw [Nat.mul_succ]; omega
    · rw [Nat.mul_add]; exact Nat.add_le_add (p.copying a s) r

def bound (c n : Nat) := 2 * n + c * ((2 * n + 1) * n)

theorem poly (c : Nat) : Poly (bound c) :=
  .add (.mul (.const 2) .id)
    (.mul (.const c) (.mul (.add (.mul (.const 2) .id) (.const 1)) .id))

theorem execute (p : LinearPass f c) (w : Tape) :
    Exec (bound c w.length) (.stage (scanner f)) w (scan f [] w).2 := by
  have h : charge [] + 2 * w.length ≤ 2 * w.length := by simp [charge]
  obtain ⟨i,j⟩ := p.cost [] w h
  exact .stage _ (by unfold bound; omega)
    (Nat.le_trans (Nat.le_trans j (Nat.mul_le_mul_left c i)) (Nat.le_add_left _ _))
    ((p.run [] [] w h).mono (Nat.le_add_right _ _))

end LinearPass
end Subtail.Section12
