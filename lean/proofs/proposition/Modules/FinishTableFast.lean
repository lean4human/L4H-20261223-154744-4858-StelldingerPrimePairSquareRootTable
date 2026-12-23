import TableJoinFast
import FastGap

namespace TableCertificate

theorem fast_partial_eq (i : ℕ) (hi : i ≤ 10000) :
    partialTerm i = ((List.range i).map sixGap).sum := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [partial_succ, ih (by omega), ← sixGap_eq_fast (by omega)]
    rw [List.range_succ, List.map_append, List.sum_append]
    simp

theorem fastTerm_eq (i : ℕ) (hi : i<10000) : fastTerm i = sixTerm i := by
  exact fast_partial_eq (i+1) (by omega)

theorem finish (h : Window 1 677867 1 10000 4 6778660) :
    (∀ i j : ℕ, i < j → j < 10000 → sixTerm i < sixTerm j) ∧
    (∀ k : ℕ, k ≤ sixTerm 9999 →
      (sixRoot k ↔ ∃ i : ℕ, i < 10000 ∧ sixTerm i = k)) := by
  have first : sixTerm 0 = 4 := by decide +kernel
  have firstFast : fastTerm 0 = 4 := (fastTerm_eq 0 (by decide)).trans first
  obtain ⟨last, forward, backward, positive⟩ := h firstFast
  have endpoint : sixTerm 9999 = 6778660 := (fastTerm_eq 9999 (by decide)).symm.trans last
  constructor
  · intro i j ij hj
    induction j with
    | zero => omega
    | succ j ih =>
      have e : sixTerm (j+1) = sixTerm j + sixGap (j+1) := by
        unfold sixTerm
        rw [List.range_succ, List.map_append, List.sum_append]
        simp
      have pos := positive (j+1) (by omega) hj
      rw [← sixGap_eq_fast hj] at pos
      by_cases eq : i=j
      · subst i
        omega
      · have less := ih (by omega) (by omega)
        omega
  · intro k hk
    rw [endpoint] at hk
    rw [SixRoot.parameter_iff]
    constructor
    · rintro (rfl | ⟨m, hm, rfl, loPrime, hiPrime⟩)
      · exact ⟨0, by decide, first⟩
      · obtain ⟨i, _, hi, eq⟩ := forward m (by omega) (by omega) ⟨loPrime, hiPrime⟩
        exact ⟨i, hi, (fastTerm_eq i hi).symm.trans eq⟩
    · rintro ⟨i, hi, rfl⟩
      cases i with
      | zero => exact Or.inl first
      | succ i =>
        obtain ⟨m, hm, _, hp, e⟩ := backward (i+1) (by omega) hi
        exact Or.inr ⟨m, by omega, (fastTerm_eq (i+1) hi).symm.trans e, hp.1, hp.2⟩

end TableCertificate
