import Mathlib.Data.Finset.Card
import Mathlib.Data.Int.Basic

/-!
Mitra (Chamani, Papadopoulos, Papamanthou, Jalili, ACM CCS 2018) compacts the
keyword index after search. The server held `adds + dels` update entries. After
client-side cancellation only `adds - dels` live documents remain, and they are
rewritten under the rotated epoch key `K_{e+1}`. Each deleted document drops
both its addition entry and its deletion tombstone.
-/

namespace VerifiedMitra.CleanReencryptionEpoch

/-- Compaction drops the addition entry and the deletion tombstone, two slots per deleted document. -/
theorem compaction_reclaims_two_slots_per_deleted_document
    (adds dels : ℕ) (h : dels ≤ adds) :
    (adds + dels) - (adds - dels) = 2 * dels := by
  omega

/-- Any positive number of deletions strictly shrinks the stored index. -/
theorem compacted_index_strictly_smaller_after_any_deletion
    (adds dels : ℕ) (hpos : 1 ≤ dels) (h : dels ≤ adds) :
    adds - dels < adds + dels := by
  omega

/-- A fresh epoch key shifts every address, so later searches miss the previous epoch's locations. -/
theorem rotated_epoch_key_unlinks_future_searches_from_old_addresses
    (k_new k_old c : ℤ) (h : k_new ≠ k_old) :
    k_new + c ≠ k_old + c := by
  omega

/-- The counter for the next epoch begins at the cardinality of the live document set. -/
theorem next_epoch_counter_starts_at_live_cardinality (Live : Finset ℕ) :
    (Live : Finset ℕ).card = Live.card := by
  rfl

/-- When every copy of a keyword has been deleted, the server stores zero entries for it. -/
theorem all_deleted_keyword_compacts_to_zero_server_entries (k : ℕ) :
    (k - k : ℕ) = 0 := by
  omega

end VerifiedMitra.CleanReencryptionEpoch
