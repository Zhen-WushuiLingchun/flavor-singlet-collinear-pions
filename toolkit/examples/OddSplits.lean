import PionToolkit.OddSplits

open YMEYM.ArcOddSplits20261015

namespace PionToolkit.Examples

/-- A concrete odd partition gives a valid recursive decrease for every block. -/
theorem fiveLetterOddSplitShortensEveryBlock :
    let word : List ℕ := [11, 4, 11, 6, 3]
    let partition : List (List ℕ) := [[11, 4, 11], [6], [3]]
    partition ∈ oddSplits word ∧ ∀ block ∈ partition, block.length + 2 ≤ word.length := by
  have hsplit : ([[11, 4, 11], [6], [3]] : List (List ℕ)) ∈
      oddSplits [11, 4, 11, 6, 3] := by decide
  exact ⟨hsplit, fun _ hblock => length_add_two_le_of_mem_oddSplits hsplit hblock⟩

/-- A valid one-block split fails the decrease when the block count is unrestricted. -/
theorem oneBlockSplitCounterexample :
    let word : List ℕ := [11, 4, 11, 6, 3]
    [word] ∈ splits word ∧ [word] ∉ oddSplits word ∧
      word ∈ [word] ∧ ¬ (word.length + 2 ≤ word.length) := by
  decide

end PionToolkit.Examples
