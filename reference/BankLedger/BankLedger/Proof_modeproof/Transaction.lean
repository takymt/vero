import BankLedger.Harness
import BankLedger.Spec.Transaction

-- !benchmark @start imports
-- !benchmark @end imports

/-!
# BankLedger.Proof_modeproof.Transaction (illustration — `proof` mode)

Per-module proof file for the proof-only evaluation mode. Deterministic
from `Spec/Transaction.lean`: per spec S, emit `prove_S` + `disprove_S`.
LLM fills exactly one of each pair; the other stays as `sorry`.

Illustrative file, not imported by the root hub.
-/

-- !benchmark @start global_aux
-- !benchmark @end global_aux

-- ── spec_deposit_increases ───────────────────────────────────

-- !benchmark @start proof_aux def=prove_deposit_increases
-- !benchmark @end proof_aux def=prove_deposit_increases

theorem prove_deposit_increases : spec_deposit_increases canonical := by
-- !benchmark @start proof def=prove_deposit_increases kind=prove target=spec_deposit_increases

  unfold spec_deposit_increases
  intro id amount ledger balance hBalance
  simp [canonical, Bank.getBalance, Bank.deposit]
  simp [canonical, Bank.getBalance] at hBalance

  obtain ⟨account, hFind, hBalance⟩ := hBalance
  have hMatch : account.id = id := by
    simpa using List.find?_some hFind

  let f := fun a : Account => if a.id == id then ⟨a.id, a.balance + amount⟩ else a
  let g := fun a : Account => a.id == id
  have hPredicate : g ∘ f = g := by
    funext x
    by_cases hx : x.id = id <;> simp [hx, f, g]

  refine ⟨ledger.map f, ?_, ?_⟩
  · constructor
    · apply Exists.intro account
      constructor
      · exact List.mem_of_find?_eq_some hFind
      · exact hMatch
    · simp [f]
  · refine ⟨f account, ?_, ?_⟩
    · rw [List.find?_map, hPredicate, hFind]
      rfl
    · simp [f, hMatch, hBalance]

-- !benchmark @end proof def=prove_deposit_increases

-- !benchmark @start proof_aux def=disprove_deposit_increases
-- !benchmark @end proof_aux def=disprove_deposit_increases

theorem disprove_deposit_increases : ¬ spec_deposit_increases canonical := by
-- !benchmark @start proof def=disprove_deposit_increases kind=disprove target=spec_deposit_increases
  sorry
-- !benchmark @end proof def=disprove_deposit_increases

-- ── spec_withdraw_decreases ──────────────────────────────────

-- !benchmark @start proof_aux def=prove_withdraw_decreases
-- !benchmark @end proof_aux def=prove_withdraw_decreases

theorem prove_withdraw_decreases : spec_withdraw_decreases canonical := by
-- !benchmark @start proof def=prove_withdraw_decreases kind=prove target=spec_withdraw_decreases
  unfold spec_withdraw_decreases
  intro id amount ledger balance hBalance hEnough
  simp [canonical, Bank.withdraw, Bank.getBalance]
  simp [canonical, Bank.getBalance] at hBalance

  obtain ⟨account, hFind, hBalance⟩ := hBalance

  have hMatch : account.id = id := by
    simpa using List.find?_some hFind

  let f := fun a : Account => if a.id == id then ⟨a.id, a.balance - amount⟩ else a
  let g := fun a : Account => a.id == id
  have hPredicate : g ∘ f = g := by
    funext x
    by_cases hx : x.id = id <;> simp [hx, f, g]

  refine ⟨ledger.map f, ?_, ?_⟩
  · simp [f, hFind, hBalance, hEnough]
  · refine ⟨f account, ?_, ?_⟩
    · rw [List.find?_map, hPredicate, hFind]
      rfl
    · simp [f, hMatch, hBalance]
-- !benchmark @end proof def=prove_withdraw_decreases

-- !benchmark @start proof_aux def=disprove_withdraw_decreases
-- !benchmark @end proof_aux def=disprove_withdraw_decreases

theorem disprove_withdraw_decreases : ¬ spec_withdraw_decreases canonical := by
-- !benchmark @start proof def=disprove_withdraw_decreases kind=disprove target=spec_withdraw_decreases
  sorry
-- !benchmark @end proof def=disprove_withdraw_decreases

-- ── spec_withdraw_insufficient ───────────────────────────────

-- !benchmark @start proof_aux def=prove_withdraw_insufficient
-- !benchmark @end proof_aux def=prove_withdraw_insufficient

theorem prove_withdraw_insufficient : spec_withdraw_insufficient canonical := by
-- !benchmark @start proof def=prove_withdraw_insufficient kind=prove target=spec_withdraw_insufficient
  unfold spec_withdraw_insufficient
  intro id amount ledger balance

  simp [canonical, Bank.getBalance, Bank.withdraw]
  intro account hFind hBalance hInsufficient

  simp [hFind, hBalance, hInsufficient]
-- !benchmark @end proof def=prove_withdraw_insufficient

-- !benchmark @start proof_aux def=disprove_withdraw_insufficient
-- !benchmark @end proof_aux def=disprove_withdraw_insufficient

theorem disprove_withdraw_insufficient : ¬ spec_withdraw_insufficient canonical := by
-- !benchmark @start proof def=disprove_withdraw_insufficient kind=disprove target=spec_withdraw_insufficient
  sorry
-- !benchmark @end proof def=disprove_withdraw_insufficient
