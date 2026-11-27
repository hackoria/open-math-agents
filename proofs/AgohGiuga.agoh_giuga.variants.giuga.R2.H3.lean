import OMAReductions.R_AgohGiuga_agoh_giuga_variants_giuga_R2

-- Step AgohGiuga.agoh_giuga.variants.giuga.R2.H3: hypothesis H3 of reduction AgohGiuga.agoh_giuga.variants.giuga.R2
-- Credit: @hackoria
-- H3 := ∀ n : ℕ, n.Composite → Squarefree n → Odd n → ¬ (3 ∣ n) →     65 ≤ n.primeFactors.card →     (∀ p ∈ n.primeFactors, 5 ≤ p) →     (∀ p ∈ n.primeFactors, p * (p - 1) ∣ (n / p - 1)) →     (∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors, ¬ (p ∣ (q - 1))) →     (∃ k : ℕ, 2 ≤ k ∧ ∑ p ∈ n.primeFactors, (1 / (p : ℚ)) - 1 / (n : ℚ) = (k : ℚ)) →     False  /- ### Section 1: Prime direction and power sums modulo p -/

theorem OMA.solution : OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R2.H3 := by
  sorry

