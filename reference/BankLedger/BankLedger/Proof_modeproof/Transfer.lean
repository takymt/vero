import BankLedger.Harness
import BankLedger.Spec.Transfer

-- !benchmark @start imports
-- !benchmark @end imports

/-!
# BankLedger.Proof_modeproof.Transfer (illustration — `proof` mode)

Per-module proof file for the proof-only evaluation mode. Deterministic
from `Spec/Transfer.lean`: per spec S, emit `prove_S` + `disprove_S`.
LLM fills exactly one of each pair; the other stays as `sorry`.

Illustrative file, not imported by the root hub.
-/

-- !benchmark @start global_aux
-- !benchmark @end global_aux

def updateBalance
    (id : AccountId)
    (update : Balance -> Balance)
    (a : Account) : Account :=
  if a.id == id then
    ⟨a.id, update a.balance⟩
  else
    a

-- ── spec_transfer_preserves_total ────────────────────────────

-- !benchmark @start proof_aux def=prove_transfer_preserves_total
-- !benchmark @end proof_aux def=prove_transfer_preserves_total

theorem prove_transfer_preserves_total : spec_transfer_preserves_total canonical := by
-- !benchmark @start proof def=prove_transfer_preserves_total kind=prove target=spec_transfer_preserves_total
  sorry
-- !benchmark @end proof def=prove_transfer_preserves_total

-- !benchmark @start proof_aux def=disprove_transfer_preserves_total
-- !benchmark @end proof_aux def=disprove_transfer_preserves_total

theorem disprove_transfer_preserves_total : ¬ spec_transfer_preserves_total canonical := by
-- !benchmark @start proof def=disprove_transfer_preserves_total kind=disprove target=spec_transfer_preserves_total
  intro hSpec
  unfold spec_transfer_preserves_total at hSpec

  let before : Ledger := [⟨1, 100⟩, ⟨1, 100⟩, ⟨2, 0⟩]
  let after : Ledger := [⟨1, 90⟩, ⟨1, 90⟩, ⟨2, 10⟩]

  have hTransfer :
      canonical.bankLedger.transfer 1 2 10 before = some after := by
    simp [canonical]
    rfl

  have hTotal :
      canonical.bankLedger.totalAssets after =
        canonical.bankLedger.totalAssets before := by
    exact (hSpec 1 2 10 before after) hTransfer

  change 190 = 200 at hTotal
  simp at hTotal

-- !benchmark @end proof def=disprove_transfer_preserves_total

-- ── spec_transfer_updates_both ───────────────────────────────

-- !benchmark @start proof_aux def=prove_transfer_updates_both
-- !benchmark @end proof_aux def=prove_transfer_updates_both

theorem prove_transfer_updates_both : spec_transfer_updates_both canonical := by
-- !benchmark @start proof def=prove_transfer_updates_both kind=prove target=spec_transfer_updates_both
  unfold spec_transfer_updates_both

  intro src dst amount ledger result srcBal dstBal
  intro hDistinct hSrcBalance hDstBalance hEnough hTransfer

  simp [canonical, Bank.getBalance] at hSrcBalance hDstBalance ⊢
  simp [canonical, Bank.transfer] at hTransfer

  let debit := updateBalance src (fun b => b - amount)
  let credit := updateBalance dst (fun b => b + amount)

  obtain ⟨srcAccount, hFindSrc, hSrcBalance⟩ := hSrcBalance
  obtain ⟨dstAccount, hFindDst, hDstBalance⟩ := hDstBalance

  have hWithdraw :
      Bank.withdraw src amount ledger =
        some (ledger.map debit) := by
    simp [Bank.withdraw, hFindSrc, hSrcBalance, hEnough]
    intro account
    simp [debit, updateBalance]

  simp [hWithdraw, Bank.deposit] at hTransfer

  let f := credit ∘ debit
  let g := fun (a: Account) => a.id == src
  let h := fun (a: Account) => a.id == dst

  have hResult : ledger.map f = result := by
    simpa [f, credit, Function.comp_def, updateBalance] using hTransfer.right
  rw [← hResult]

  have hPredicateG : g ∘ f = g := by
    funext x
    simp [f, g, credit, debit, updateBalance]
    split <;> split <;> rfl

  have hPredicateH : h ∘ f = h := by
    funext x
    simp [f, h, credit, debit, updateBalance]
    split <;> split <;> rfl

  have hSrcId : srcAccount.id = src := by
    simpa using List.find?_some hFindSrc

  have hDstId : dstAccount.id = dst := by
    simpa using List.find?_some hFindDst

  constructor
  · refine ⟨⟨src, srcBal - amount⟩, ?_, ?_ ⟩
    · rw [List.find?_map]
      change Option.map f (ledger.find? (g ∘ f)) = some ⟨src, srcBal - amount⟩
      simp [hPredicateG]
      refine ⟨srcAccount, ?_, ?_⟩
      · exact hFindSrc
      · rw [<- hSrcBalance]
        simp [f, credit, debit, updateBalance, hSrcId, hDistinct]
    · rfl
  · refine ⟨⟨dst, dstBal + amount⟩, ?_, ?_ ⟩
    · rw [List.find?_map]
      change Option.map f (ledger.find? (h ∘ f)) = some ⟨dst, dstBal + amount⟩
      simp [hPredicateH]
      refine ⟨dstAccount, ?_, ?_⟩
      · exact hFindDst
      · rw [<- hDstBalance]
        simp [f, credit, debit, updateBalance, hDstId, Ne.symm hDistinct]
    · rfl

-- !benchmark @end proof def=prove_transfer_updates_both

-- !benchmark @start proof_aux def=disprove_transfer_updates_both
-- !benchmark @end proof_aux def=disprove_transfer_updates_both

theorem disprove_transfer_updates_both : ¬ spec_transfer_updates_both canonical := by
-- !benchmark @start proof def=disprove_transfer_updates_both kind=disprove target=spec_transfer_updates_both
  sorry
-- !benchmark @end proof def=disprove_transfer_updates_both
