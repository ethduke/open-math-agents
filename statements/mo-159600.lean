import Mathlib

/-!
# Placing the 16 line/blank edge tiles on a 4 × 4 board

Source: https://mathoverflow.net/questions/159600
Credit: @ethduke

The question: each side of a square is painted with one of two colours, drawn as a blank side or
as a line from the centre of the square to the midpoint of that side. This gives 16 squares
(tiles). Count the ways to put them together in a 4 × 4 square such that
1. each tile is used once;
2. it is not permitted to rotate or reflect the tiles;
3. each outgoing line must join another line; in particular no line may touch the border of the
   big square.
The asker's backtracking program gives 652, and the question is whether this can be proven.

Answer stated: 652. The statement says that the number of such arrangements is exactly 652.

How the question is encoded:
- A side of a tile is a number `s : Fin 4`: 0 is the top, 1 the right, 2 the bottom, 3 the left
  side. A tile is `t : Fin 4 → Bool`, with `t s = true` when it has a line on side `s`. The 16
  functions `Fin 4 → Bool` are the 16 tiles.
- A cell of the board is `(row, column) : Fin 4 × Fin 4`, row 0 at the top, column 0 at the left.
  The cell across side `s` of `(r, c)` is `(r + dRow s, c + dCol s)`, computed in `ℤ`, when it is
  on the board; across the top that is the row above, and so on.
- An arrangement is a map `P` from the 16 cells to tiles. No rotation or reflection: the tile on a
  cell keeps its sides where they are, so side `s` of the tile `P x` lies on side `s` of the cell
  `x`. Each tile used once means that `P` is a bijection.
- The line rule: whenever the tile on `x` has a line on side `s`, there is a cell `y` across side
  `s` of `x` whose tile has a line on the facing side `s + 2` (in `Fin 4`: top faces bottom, right
  faces left). A line on the border of the board has no cell across it, so it is excluded, as the
  question says.
- Arrangements are counted as maps, so two arrangements that differ by a rotation or reflection
  of the whole board count separately. This is the convention of the asker's count: 652 such maps
  exist, and up to the 8 symmetries of the board there are 82 of them.

Left out: the second ask, the real problem with 256 tiles that may also have lines along the
diagonals, placed on a 16 × 16 board (how many solutions exist?). It is left out because it is
open: the asker only has an upper bound of about 3.29 × 10^272, the answers give upper bounds, a
method for estimates and related puzzles, and no count is known, so there is no answer to state.
Its diagonal rule (lines meeting at the corners) is also not spelled out in the text. The
statement covers the first part (the 16 tiles on the 4 × 4 board) only.

The question had three posted answers and no accepted answer when read (2026-11-29 UTC); none of
them proves the count 652. The proof given for this statement (an exhaustive search checked by
the Lean kernel) is this submission's own.
-/

namespace OMA.S_mo_159600

/-- The change of row when crossing side `s` of a cell: up, none, down, none. -/
def dRow : Fin 4 → ℤ := ![-1, 0, 1, 0]

/-- The change of column when crossing side `s` of a cell: none, right, none, left. -/
def dCol : Fin 4 → ℤ := ![0, 1, 0, -1]

theorem main :
    Nat.card {P : Fin 4 × Fin 4 → Fin 4 → Bool //
      Function.Bijective P ∧
      ∀ (x : Fin 4 × Fin 4) (s : Fin 4), P x s = true →
        ∃ y : Fin 4 × Fin 4, ((y.1 : ℕ) : ℤ) = (x.1 : ℕ) + dRow s ∧
          ((y.2 : ℕ) : ℤ) = (x.2 : ℕ) + dCol s ∧ P y (s + 2) = true} = 652 := by
  sorry

end OMA.S_mo_159600
