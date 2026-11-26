import LowerRankGram
import LowerRankSpecialization

set_option autoImplicit false

namespace PionProjection.KLTResidue

theorem lower_rank : LowerRankContract := by
  intro m hm
  constructor
  · by_cases hm4 : 4 ≤ m
    · obtain ⟨_, h⟩ := lower_rank_same_regular m hm4 positive_unit_table_channel
      exact nonzero_at_regular_value h (lower_rank_same_at_one m hm)
    · have he : m = 3 := by omega
      subst m
      obtain ⟨_, h⟩ := lower_rank_three_regular
      exact nonzero_at_regular_value h (lower_rank_same_at_one 3 (by decide))
  · exact lower_rank_mixed m hm

end PionProjection.KLTResidue
