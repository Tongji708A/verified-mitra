import Mathlib.Data.Finset.Card
import Mathlib.Data.Int.Basic

/-!
Mitra (Chamani, Papadopoulos, Papamanthou, Jalili, ACM CCS 2018) cancels
additions against deletions on the client before phase-2 file retrieval.
The live set is `Added \ Deleted`. A repeated deletion tombstone does not
change that set, and a nonempty deletion subset strictly shrinks the fetch.
-/

namespace VerifiedMitra.BackwardPrivateCancel

/-- Documents still eligible for retrieval after client-side cancellation. -/
def Live (Added Deleted : Finset ℕ) : Finset ℕ :=
  Added \ Deleted

/-- Every deleted identifier is excluded from the set the client fetches. -/
theorem client_filters_out_all_deleted_documents_before_fetch
    (Added Deleted : Finset ℕ) :
    ∀ d ∈ Deleted, d ∉ (Added \ Deleted) := by
  intro d hd
  simp [hd]

/-- An added identifier that was never deleted is still retrieved. -/
theorem surviving_undeleted_documents_all_retrieved
    (Added Deleted : Finset ℕ) :
    ∀ d, d ∈ Added → d ∉ Deleted → d ∈ (Added \ Deleted) := by
  intro d ha hnd
  simp [ha, hnd]

/-- Applying the same deletion tombstone twice leaves the live set unchanged. -/
theorem duplicate_delete_tombstone_idempotent
    (Added Deleted : Finset ℕ) :
    (Added \ Deleted) \ Deleted = Added \ Deleted := by
  ext x
  simp

/-- A nonempty set of deletions inside the added set strictly reduces the fetch count. -/
theorem document_fetch_count_strictly_less_when_deletions_occur
    (Added Deleted : Finset ℕ) (hsub : Deleted ⊆ Added) (hne : Deleted.Nonempty) :
    (Added \ Deleted).card < Added.card := by
  rcases hne with ⟨d, hd⟩
  have h1 := Finset.card_sdiff_add_card_eq_card hsub
  have h2 : 1 ≤ Deleted.card := Finset.card_pos.mpr ⟨d, hd⟩
  omega

/-- Adding document 42 and then deleting it fetches no files. -/
theorem add_then_delete_single_doc_fetches_zero_files :
    (({42} : Finset ℕ) \ {42}).card = 0 := by
  decide

end VerifiedMitra.BackwardPrivateCancel
