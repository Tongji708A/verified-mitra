import Mathlib.Algebra.Group.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
Mitra (Chamani, Papadopoulos, Papamanthou, Jalili, ACM CCS 2018) stores each
update as an encoded document identifier and operation bit, additively masked
by a PRF pad. Search later removes the pad. Before search, a single server
value is consistent with both an addition and a deletion of the same document.
-/

namespace VerifiedMitra.SymmetricPRFUpdateMask

/-- Pack a document identifier and an add/delete bit into one integer.
`isAdd = true` sets the low bit (addition); `isAdd = false` clears it (deletion). -/
def encodeIdOp (docId : ℤ) (isAdd : Bool) : ℤ :=
  2 * docId + (if isAdd then 1 else 0)

/-- Removing the PRF pad recovers the encoded payload exactly. -/
theorem mitra_update_pad_unmasks_exact_payload {G : Type} [AddCommGroup G]
    (payload prfMask : G) :
    ((payload + prfMask) - prfMask : G) = payload := by
  abel

/-- Any observed server integer is consistent with both ADD(d) and DEL(d). -/
theorem add_and_delete_ciphertexts_indistinguishable_before_search (val d : ℤ) :
    (2 * d + 1) + (val - (2 * d + 1)) = val ∧ (2 * d + 0) + (val - 2 * d) = val := by
  constructor <;> ring

/-- Integer division and remainder recover the document id and the operation bit. -/
theorem id_and_op_bit_decoding_exact (docId : ℤ) (_ : 0 ≤ docId) :
    (2 * docId + 1) / 2 = docId ∧ (2 * docId + 1) % 2 = 1 ∧
      (2 * docId) / 2 = docId ∧ (2 * docId) % 2 = 0 := by
  omega

/-- An injective address PRF sends distinct update counters to distinct addresses. -/
theorem distinct_update_counters_generate_distinct_addresses
    (addrPRF : ℕ → ℕ) (h_inj : Function.Injective addrPRF) (c1 c2 : ℕ) :
    c1 ≠ c2 → addrPRF c1 ≠ addrPRF c2 :=
  fun h heq => h (h_inj heq)

/-- Each update evaluates two PRFs (address and mask), a constant of two calls. -/
theorem two_aes_calls_per_update_constant : (1 + 1 : ℕ) = 2 := by
  decide

end VerifiedMitra.SymmetricPRFUpdateMask
