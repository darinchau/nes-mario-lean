import NesMario.Bounds.Parser

/-! The scrolling parser cursor, from room entry to the next column. -/
namespace NesMario.Bounds

structure ColumnCursor where
  page : Nat -- $0725
  col : Nat  -- $0726
  buf : Nat  -- $06a0
  deriving BEq, Repr

namespace ColumnCursor

/-- `$8ff3..$901e`. `$0726` is not written here. GetScreenPosition returns the
right-edge page in A: adding 255 to a nonzero screen-left X carries into it. -/
def load (halfway alt entrance leftX col : Nat) : ColumnCursor :=
  let p := if alt = 0 then halfway else entrance
  ⟨p, col, ((p + (if leftX = 0 then 0 else 1)) % 2) * 16⟩

/-- `$92db..$92f6`, including the distinction between testing the low nibble and
storing it: nonzero low nibble leaves the full incremented byte in `$0726`. -/
def advance (c : ColumnCursor) : ColumnCursor :=
  let x := (c.col + 1) % 256
  let wrap := x % 16 = 0
  ⟨if wrap then (c.page + 1) % 256 else c.page, if wrap then 0 else x, (c.buf + 1) % 32⟩

/-- The physical buffer column is the world column modulo its two-page capacity. -/
def Aligned (c : ColumnCursor) : Prop :=
  c.col < 16 ∧ c.buf = (16 * c.page + c.col) % 32

theorem load_aligned (halfway alt entrance : Nat) : Aligned (load halfway alt entrance 0 0) := by
  simp [Aligned, load]
  split <;> omega

theorem advance_aligned {c : ColumnCursor} (h : Aligned c) : Aligned c.advance := by
  obtain ⟨hc, hb⟩ := h
  simp only [Aligned, advance, hb, Nat.mod_eq_of_lt (show c.col + 1 < 256 by omega)]
  split <;> simp_all <;> omega

end ColumnCursor
end NesMario.Bounds
