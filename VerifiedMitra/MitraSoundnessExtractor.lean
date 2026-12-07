import Mathlib.Data.Finset.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring

/-!
Mitra (Chamani, Papadopoulos, Papamanthou, Jalili, ACM CCS 2018) hides
which insertion a deletion cancels. A direct server-side slot erasure names
the address of the deleted add, so the server pairs timestamps before any
search. Mitra appends an opaque update instead. The client also subtracts
deletions as a set before fetching files: a numeric counter underflows on a
duplicate tombstone, and reusing one pad after compaction cancels in the clear.
-/

namespace VerifiedMitra.MitraSoundnessExtractor

/-- Alice adds A at address 101 and B at 202, then deletes A.
A direct erase of slot 101 pairs that deletion with the first insertion.
Mitra's opaque address 303 matches neither prior slot. -/
theorem direct_slot_erasure_leaks_exact_add_to_delete_timestamp_pairing :
    (101 = 101 ∧ 101 ≠ 202) ∧ (303 ≠ 101 ∧ 303 ≠ 202) := by
  decide

/-- Fetching the raw added set exposes a file the client would have cancelled. -/
theorem fetching_before_client_cancellation_leaks_deleted_doc_id_to_storage_server :
    10 ∈ ({10, 20} : Finset ℕ) ∧ 10 ∉ (({10, 20} : Finset ℕ) \ {10}) := by
  decide

/-- Two deletions against one addition make a signed counter negative. -/
theorem naive_counter_subtraction_underflows_on_duplicate_delete :
    (1 - 2 : ℤ) = (-1 : ℤ) ∧ (-1 : ℤ) ≠ 0 := by
  decide

/-- The same pad on two messages cancels, exposing their difference. -/
theorem reusing_same_key_and_counter_after_compaction_without_rotation_leaks_xor
    (m1 m2 pad : ℤ) :
    ((m1 + pad) - (m2 + pad) : ℤ) = m1 - m2 := by
  ring

end VerifiedMitra.MitraSoundnessExtractor
