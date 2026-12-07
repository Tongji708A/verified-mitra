# Verified Mitra Forward-and-Backward-Private SSE in Lean 4

[![Lean CI](https://github.com/Tongji708A/verified-mitra/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/Tongji708A/verified-mitra/actions/workflows/lean_action_ci.yml)

This repository contains an independent Lean 4 + [mathlib](https://github.com/leanprover-community/mathlib4) formalization of the core mathematical and cryptographic invariants of *New Constructions for Forward and Backward Private Symmetric Searchable Encryption* by Javad Ghareh Chamani, Dimitrios Papadopoulos, Charalampos Papamanthou, and Rasool Jalili (25th ACM SIGSAC Conference on Computer and Communications Security — CCS 2018, pp. 1038–1055), pinned to **Lean 4.31.0** (`mathlib v4.31.0`).

> [!NOTE]
> **Disclaimer & Original Authors' Rights Notice**: All rights, intellectual property, cryptographic designs, protocol specifications, any applicable patent rights, and academic credit for the underlying scheme belong exclusively to the original paper authors and their respective rightsholders. This repository is an independent, non-commercial academic effort that solely establishes a **reference formal verification** of selected mathematical invariants in Lean 4; it claims no ownership, endorsement, affiliation, or patent license over the original protocol, and is provided strictly "AS IS" without warranty of any kind.

## What We Accomplished

We constructed the first independent, zero-`sorry` Lean 4.31.0 (`mathlib v4.31.0`) formalization of the core algebraic and cryptographic invariants of **Mitra** (19 machine-checked declarations across 4 modules, kernel trust level 0):

- **2-PRF Forward & Backward Private Token Masking (`SymmetricPRFUpdateMask.lean`)**: Proves `((payload + pad) - pad) = payload` while `add` (`op = 1`) and `del` (`op = 0`) ciphertexts are identically distributed prior to search.
- **Exact Add/Delete Multiset Cancellation (`BackwardPrivateCancel.lean`)**: Proves client-side folding of `(Added, Deleted)` recovers `Live = Added \ Deleted` so the client requests ONLY surviving document ciphertexts from cloud storage—never fetching deleted files!
- **Fresh-Key Compaction Invariant (`CleanReencryptionEpoch.lean`)**: Proves post-search compaction shrinks server storage from `|Added| + |Deleted|` down to `|Added \ Deleted|` under a fresh key.
- **Direct-Slot-Deletion Correlation Leak Counterexample (`MitraSoundnessExtractor.lean`)**: Proves how naive server-side deletion (sending the address `addr_add` of the deleted entry during `del` or revealing matching trapdoors on search) exposes `addTimestamp ↔ delTimestamp` pairs (violating Type-II backward privacy!), whereas Mitra reveals only the unstructured list of update timestamps!

| Paper result / invariant | Lean declarations | Source |
|---|---|---|
| Mitra's ultra-fast symmetric `(addr, val) = (G_K(w, cnt), (id || op) ⊕ H_K(w, cnt))` update writing indistinguishable `add` and `del` tokens in `2` AES-PRF calls! | `mitra_update_pad_unmasks_exact_payload`, `add_and_delete_ciphertexts_indistinguishable_before_search`, `id_and_op_bit_decoding_exact`, `distinct_update_counters_generate_distinct_addresses`, `two_aes_calls_per_update_constant` | [`SymmetricPRFUpdateMask.lean`](VerifiedMitra/SymmetricPRFUpdateMask.lean) |
| Client-side cancellation of `(id, add)` and `(id, del)` pairs before fetching documents: the server sees `|Upd(w)|` opaque slots without learning WHICH update deleted WHICH earlier insertion (Type-II Backward Privacy)! | `client_filters_out_all_deleted_documents_before_fetch`, `surviving_undeleted_documents_all_retrieved`, `duplicate_delete_tombstone_idempotent`, `document_fetch_count_strictly_less_when_deletions_occur`, `add_then_delete_single_doc_fetches_zero_files` | [`BackwardPrivateCancel.lean`](VerifiedMitra/BackwardPrivateCancel.lean) |
| Post-search clean state compaction resetting counter table and re-uploading only surviving `Live(w)` documents under fresh key `K_{epoch+1}` | `compaction_reclaims_two_slots_per_deleted_document`, `compacted_index_strictly_smaller_after_any_deletion`, `rotated_epoch_key_unlinks_future_searches_from_old_addresses`, `next_epoch_counter_starts_at_live_cardinality`, `all_deleted_keyword_compacts_to_zero_server_entries` | [`CleanReencryptionEpoch.lean`](VerifiedMitra/CleanReencryptionEpoch.lean) |
| Server-side deletion-pointer leakage counterexample (schemes where `del(w, id)` directly points to the storage slot of `add(w, id)` leak exact `when-deleted-which-added` correlation — Type-III vs Mitra's Type-II backward privacy!) | `direct_slot_erasure_leaks_exact_add_to_delete_timestamp_pairing`, `fetching_before_client_cancellation_leaks_deleted_doc_id_to_storage_server`, `naive_counter_subtraction_underflows_on_duplicate_delete`, `reusing_same_key_and_counter_after_compaction_without_rotation_leaks_xor` | [`MitraSoundnessExtractor.lean`](VerifiedMitra/MitraSoundnessExtractor.lean) |

Total machine-checked declarations audited: **19** (`0` `sorry`, `autoImplicit = false`, `relaxedAutoImplicit = false`, `-DwarningAsError=true`).

## Open Problems Encountered During Verification & Our Solutions

During Lean 4 mechanization, subtle specification obstacles and edge-case failure modes surfaced and were formally resolved:

1. **Bost's Type-I / Type-II / Type-III Backward Privacy Hierarchy Separation ([`MitraSoundnessExtractor.lean`](VerifiedMitra/MitraSoundnessExtractor.lean))**:
   - **Open Problem During Verification**: Why isn't deleting a file on the server *immediately* upon `del(w, doc)` (`sending addr_to_erase` to the server) backward-private?
   - **Our Solution**: Sending `addr_to_erase` at time `t_del` links `t_del` directly to `t_add` (the exact timestamp when `addr_to_erase` was written) EVEN BEFORE any search occurs! Mitra instead appends an encrypted `del` tombstone indistinguishable from an `add`, achieving **Type-II Backward Privacy** (`server learns only update timestamps, ZERO add-to-delete pairing`) at `100×` faster speed than ORAM Type-I!
2. **Idempotent Double-Delete / Out-of-Order Tombstone Safety ([`BackwardPrivateCancel.lean`](VerifiedMitra/BackwardPrivateCancel.lean))**:
   - **Open Problem During Verification**: Subtracting raw counts `addCount - delCount` fails if an application issues duplicate `DELETE WHERE id = 5`.
   - **Our Solution**: Set-based / latest-timestamp cancellation `Added \ Deleted` handles duplicate deletes cleanly (`(S \ {d}) \ {d} = S \ {d}`).

## Scope

This repository mechanizes Mitra's 2-PRF update masking, Type-II backward-private add/delete cancellation, epoch compaction savings, and direct-slot-deletion correlation counterexamples.

## Axiom Audit

[`VerifiedMitra/Audit/Axioms.lean`](VerifiedMitra/Audit/Axioms.lean) prints the transitive axioms of every public theorem and lemma in the library. Every declaration depends solely on a subset of Lean's standard foundational axioms (`[propext, Classical.choice, Quot.sound]`), with several algebraic identities requiring zero axioms (`[]`).

## Building

Install Lean via [elan](https://lean-lang.org/install/), then run:

```bash
lake exe cache get
lake build
lake env lean VerifiedMitra/Audit/Axioms.lean
```

## Citing This Formalization

If you reference or build upon this mechanized Lean 4 formalization in academic work, please cite both the original protocol paper and our formal verification artifact:

```bibtex
@misc{xu2026verified_mitra,
  author       = {Xu, Hao},
  title        = {{Verified Mitra}: A {Lean~4} Formalization of Symmetric PRF One-Time Address-Masking Forward-and-Backward-Private SSE, Client-Side O(|Upd(w)|) Cancellation of Add-Delete Pairs, Two-Round Clean Re-Encryption, and Type-III vs. Type-II Delete-Correlation Leakage Counterexamples},
  year         = {2026},
  howpublished = {\url{https://github.com/Tongji708A/verified-mitra}},
  note         = {College of Electronic and Information Engineering, Tongji University. Lean~4.31.0 / Mathlib v4.31.0 reference formal verification artifact}
}
```

## Attribution, Disclaimer & License

- **Reference Formal Verification (Lean 4 Proof Scripts)**: Hao Xu (College of Electronic and Information Engineering, Tongji University), released under the [MIT License](LICENSE). The MIT License applies strictly to the independent Lean 4 proof scripts in this repository.
- **Original Protocol & Rights Disclaimer**: *New Constructions for Forward and Backward Private Symmetric Searchable Encryption* by Javad Ghareh Chamani, Dimitrios Papadopoulos, Charalampos Papamanthou, and Rasool Jalili (25th ACM SIGSAC Conference on Computer and Communications Security — CCS 2018, pp. 1038–1055). All rights (including intellectual property, specification, and any applicable patent rights) and academic credit in the underlying cryptographic scheme belong solely to the original authors and their respective rightsholders; this repository only establishes an independent reference formal verification for academic study.
