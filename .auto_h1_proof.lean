import OMAReductions.R_PfisterPythagorasNumber_pfister_problem_variants_lower_bound_R1_H1_R1
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic

-- Step PfisterPythagorasNumber.pfister_problem.variants.lower_bound.R1.H1.R1.H1
-- Credit: @hackoria

open scoped Polynomial

namespace OMA.Cassels3Sq

private abbrev K : Type := RatFunc ℝ

private lemma exists_real_not_root (p : ℝ[X]) (hp : p ≠ 0) : ∃ t : ℝ, p.eval t ≠ 0 := by
  have hinf : (Set.Ici (0 : ℝ)).Infinite := Set.Ici_infinite 0
  obtain ⟨t, _, htnr⟩ := hinf.exists_notMem_finset p.roots.toFinset
  refine ⟨t, fun h0 => htnr ?_⟩
  rw [Multiset.mem_toFinset, Polynomial.mem_roots hp]
  exact h0

private lemma real_poly_sum_sq_eq_zero {p₁ p₂ p₃ : ℝ[X]}
    (h : p₁ * p₁ + p₂ * p₂ + p₃ * p₃ = 0) : p₁ = 0 ∧ p₂ = 0 ∧ p₃ = 0 := by
  have hev : ∀ t : ℝ, p₁.eval t = 0 ∧ p₂.eval t = 0 ∧ p₃.eval t = 0 := fun t => by
    have ht := congr_arg (Polynomial.eval t) h
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_zero] at ht
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith
  have h0 : ∀ q : ℝ[X], (∀ t : ℝ, q.eval t = 0) → q = 0 := fun q hq => by
    by_contra hne
    obtain ⟨t, ht⟩ := exists_real_not_root q hne
    exact ht (hq t)
  exact ⟨h0 p₁ fun t => (hev t).1, h0 p₂ fun t => (hev t).2.1, h0 p₃ fun t => (hev t).2.2⟩

private lemma ratFunc_sum_sq_eq_zero {a b c : K}
    (h : a * a + b * b + c * c = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  have had := RatFunc.denom_ne_zero a
  have hbd := RatFunc.denom_ne_zero b
  have hcd := RatFunc.denom_ne_zero c
  set D : ℝ[X] := a.denom * b.denom * c.denom
  have hD : D ≠ 0 := mul_ne_zero (mul_ne_zero had hbd) hcd
  set p₁ : ℝ[X] := a.num * b.denom * c.denom
  set p₂ : ℝ[X] := a.denom * b.num * c.denom
  set p₃ : ℝ[X] := a.denom * b.denom * c.num
  have ha : algebraMap ℝ[X] K D * a = algebraMap ℝ[X] K p₁ := by
    rw [← RatFunc.num_div_denom a]; simp only [D, p₁, map_mul]
    field_simp [RatFunc.algebraMap_ne_zero had]
  have hb : algebraMap ℝ[X] K D * b = algebraMap ℝ[X] K p₂ := by
    rw [← RatFunc.num_div_denom b]; simp only [D, p₂, map_mul]
    field_simp [RatFunc.algebraMap_ne_zero hbd]
  have hc : algebraMap ℝ[X] K D * c = algebraMap ℝ[X] K p₃ := by
    rw [← RatFunc.num_div_denom c]; simp only [D, p₃, map_mul]
    field_simp [RatFunc.algebraMap_ne_zero hcd]
  have hsum : p₁ * p₁ + p₂ * p₂ + p₃ * p₃ = 0 := by
    apply RatFunc.algebraMap_injective ℝ
    simp only [map_add, map_mul, map_zero]
    rw [← ha, ← hb, ← hc]
    calc (algebraMap ℝ[X] K D * a) * (algebraMap ℝ[X] K D * a) +
        (algebraMap ℝ[X] K D * b) * (algebraMap ℝ[X] K D * b) +
        (algebraMap ℝ[X] K D * c) * (algebraMap ℝ[X] K D * c)
        = (algebraMap ℝ[X] K D) ^ 2 * (a * a + b * b + c * c) := by ring
      _ = 0 := by rw [h, mul_zero]
  obtain ⟨hp1, hp2, hp3⟩ := real_poly_sum_sq_eq_zero hsum
  have hDK : algebraMap ℝ[X] K D ≠ 0 := RatFunc.algebraMap_ne_zero hD
  refine ⟨?_, ?_, ?_⟩
  · exact (mul_eq_zero.mp (ha.trans (by rw [hp1, map_zero]))).resolve_left hDK
  · exact (mul_eq_zero.mp (hb.trans (by rw [hp2, map_zero]))).resolve_left hDK
  · exact (mul_eq_zero.mp (hc.trans (by rw [hp3, map_zero]))).resolve_left hDK

private lemma polyK_sum_sq_eq_zero {p₁ p₂ p₃ : K[X]}
    (h : p₁ * p₁ + p₂ * p₂ + p₃ * p₃ = 0) : p₁ = 0 ∧ p₂ = 0 ∧ p₃ = 0 := by
  by_contra hne
  set m := max p₁.natDegree (max p₂.natDegree p₃.natDegree)
  have hterm : ∀ q : K[X], q.natDegree ≤ m → (q * q).coeff (2 * m) = q.coeff m * q.coeff m := by
    intro q hq
    rw [Polynomial.coeff_mul, Finset.sum_eq_single (m, m)]
    · intro ⟨i, j⟩ hij hne'
      rw [Finset.mem_antidiagonal] at hij
      by_cases hi : m < i
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < i), zero_mul]
      · have hj : m < j := by by_contra hle; apply hne'; ext <;> omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < j), mul_zero]
    · intro h'; exact absurd (Finset.mem_antidiagonal.mpr (by omega)) h'
  have hsum : p₁.coeff m * p₁.coeff m + p₂.coeff m * p₂.coeff m + p₃.coeff m * p₃.coeff m = 0 := by
    have hc := congr_arg (fun q : K[X] => q.coeff (2 * m)) h
    rw [Polynomial.coeff_zero, Polynomial.coeff_add, Polynomial.coeff_add,
      hterm p₁ (le_max_left _ _),
      hterm p₂ ((le_max_left _ _).trans (le_max_right _ _)),
      hterm p₃ ((le_max_right _ _).trans (le_max_right _ _))] at hc
    exact hc
  obtain ⟨hc1, hc2, hc3⟩ := ratFunc_sum_sq_eq_zero hsum
  have h1 : m = p₁.natDegree ∨ m = p₂.natDegree ∨ m = p₃.natDegree := by dsimp only [m]; omega
  by_cases hm0 : m = 0
  · have hp1 : p₁ = 0 := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero (by omega : p₁.natDegree = 0)]
      rw [hm0] at hc1; simp [hc1]
    have hp2 : p₂ = 0 := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero (by omega : p₂.natDegree = 0)]
      rw [hm0] at hc2; simp [hc2]
    have hp3 : p₃ = 0 := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero (by omega : p₃.natDegree = 0)]
      rw [hm0] at hc3; simp [hc3]
    exact hne ⟨hp1, hp2, hp3⟩
  · rcases h1 with heq | heq | heq
    · have hp : p₁ ≠ 0 := fun h0 => by rw [h0, Polynomial.natDegree_zero] at heq; omega
      exact Polynomial.leadingCoeff_ne_zero.mpr hp (by rw [Polynomial.leadingCoeff, ← heq]; exact hc1)
    · have hp : p₂ ≠ 0 := fun h0 => by rw [h0, Polynomial.natDegree_zero] at heq; omega
      exact Polynomial.leadingCoeff_ne_zero.mpr hp (by rw [Polynomial.leadingCoeff, ← heq]; exact hc2)
    · have hp : p₃ ≠ 0 := fun h0 => by rw [h0, Polynomial.natDegree_zero] at heq; omega
      exact Polynomial.leadingCoeff_ne_zero.mpr hp (by rw [Polynomial.leadingCoeff, ← heq]; exact hc3)

private lemma cassels_descent (f : K[X]) :
    ∀ n : ℕ, ∀ (d p₁ p₂ p₃ : K[X]), d ≠ 0 → d.natDegree = n →
      f * (d * d) = p₁ * p₁ + p₂ * p₂ + p₃ * p₃ →
      IsSumSqOfLength 3 f := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro d p₁ p₂ p₃ hd hdeg heq
    by_cases hn0 : n = 0
    · have hd0 : d.natDegree = 0 := hdeg.trans hn0
      obtain ⟨c, rfl⟩ := Polynomial.natDegree_eq_zero.mp hd0
      have hc : c ≠ 0 := fun h0 => hd (by simp [h0])
      refine ⟨fun i => match i with
        | 0 => Polynomial.C c⁻¹ * p₁
        | 1 => Polynomial.C c⁻¹ * p₂
        | 2 => Polynomial.C c⁻¹ * p₃, ?_⟩
      rw [Fin.sum_univ_three]
      have hcc : Polynomial.C c⁻¹ * Polynomial.C c = (1 : K[X]) := by
        rw [← map_mul, inv_mul_cancel₀ hc, map_one]
      calc f = f * (Polynomial.C c * Polynomial.C c) * (Polynomial.C c⁻¹ * Polynomial.C c⁻¹) := by
              linear_combination -f * Polynomial.C c * Polynomial.C c⁻¹ * hcc - f * hcc
        _ = (p₁ * p₁ + p₂ * p₂ + p₃ * p₃) * (Polynomial.C c⁻¹ * Polynomial.C c⁻¹) := by rw [heq]
        _ = Polynomial.C c⁻¹ * p₁ * (Polynomial.C c⁻¹ * p₁) +
            Polynomial.C c⁻¹ * p₂ * (Polynomial.C c⁻¹ * p₂) +
            Polynomial.C c⁻¹ * p₃ * (Polynomial.C c⁻¹ * p₃) := by ring
    · have hdpos : 0 < d.natDegree := by omega
      set q₁ := p₁ / d; set r₁ := p₁ % d
      set q₂ := p₂ / d; set r₂ := p₂ % d
      set q₃ := p₃ / d; set r₃ := p₃ % d
      have hdiv1 : p₁ = d * q₁ + r₁ := (EuclideanDomain.div_add_mod p₁ d).symm
      have hdiv2 : p₂ = d * q₂ + r₂ := (EuclideanDomain.div_add_mod p₂ d).symm
      have hdiv3 : p₃ = d * q₃ + r₃ := (EuclideanDomain.div_add_mod p₃ d).symm
      by_cases hr : r₁ = 0 ∧ r₂ = 0 ∧ r₃ = 0
      · obtain ⟨hr1, hr2, hr3⟩ := hr
        rw [hr1, add_zero] at hdiv1
        rw [hr2, add_zero] at hdiv2
        rw [hr3, add_zero] at hdiv3
        refine ⟨fun i => match i with | 0 => q₁ | 1 => q₂ | 2 => q₃, ?_⟩
        rw [Fin.sum_univ_three]
        have hmul : (f - (q₁ * q₁ + q₂ * q₂ + q₃ * q₃)) * (d * d) = 0 := by
          rw [hdiv1, hdiv2, hdiv3] at heq
          linear_combination heq
        have hsub : f - (q₁ * q₁ + q₂ * q₂ + q₃ * q₃) = 0 :=
          (mul_eq_zero.mp hmul).resolve_right (mul_ne_zero hd hd)
        exact sub_eq_zero.mp hsub
      · set Q := f - (q₁ * q₁ + q₂ * q₂ + q₃ * q₃)
        set B := f * d - (p₁ * q₁ + p₂ * q₂ + p₃ * q₃)
        set d' := 2 * B - d * Q
        set p₁' := 2 * B * q₁ - Q * p₁
        set p₂' := 2 * B * q₂ - Q * p₂
        set p₃' := 2 * B * q₃ - Q * p₃
        have hdd' : d * d' = r₁ * r₁ + r₂ * r₂ + r₃ * r₃ := by
          dsimp only [d', B, Q]
          have hr1' : r₁ = p₁ - d * q₁ := by linear_combination -hdiv1
          have hr2' : r₂ = p₂ - d * q₂ := by linear_combination -hdiv2
          have hr3' : r₃ = p₃ - d * q₃ := by linear_combination -hdiv3
          rw [hr1', hr2', hr3']
          linear_combination heq
        have hd'ne : d' ≠ 0 := by
          intro h0
          rw [h0, mul_zero] at hdd'
          exact hr (polyK_sum_sq_eq_zero hdd'.symm)
        have hrdeg : ∀ r : K[X], (r = 0 ∨ r.natDegree < d.natDegree) →
            (r * r).natDegree ≤ 2 * (d.natDegree - 1) := by
          intro r h
          rcases h with rfl | hlt
          · simp
          · calc (r * r).natDegree ≤ r.natDegree + r.natDegree := Polynomial.natDegree_mul_le
              _ ≤ 2 * (d.natDegree - 1) := by omega
        have hrem : ∀ p : K[X], p % d = 0 ∨ (p % d).natDegree < d.natDegree := fun p => by
          by_cases h0 : p % d = 0
          · exact Or.inl h0
          · exact Or.inr (Polynomial.natDegree_mod_lt p (by omega : d.natDegree ≠ 0))
        have hsumdeg : (r₁ * r₁ + r₂ * r₂ + r₃ * r₃).natDegree ≤ 2 * (d.natDegree - 1) := by
          exact (Polynomial.natDegree_add_le _ _).trans (max_le
            ((Polynomial.natDegree_add_le _ _).trans (max_le
              (hrdeg r₁ (hrem p₁)) (hrdeg r₂ (hrem p₂))))
            (hrdeg r₃ (hrem p₃)))
        have hd'deg : d'.natDegree < n := by
          have h1 : d.natDegree + d'.natDegree = (r₁ * r₁ + r₂ * r₂ + r₃ * r₃).natDegree := by
            rw [← hdd', Polynomial.natDegree_mul hd hd'ne]
          omega
        have heq' : f * (d' * d') = p₁' * p₁' + p₂' * p₂' + p₃' * p₃' := by
          dsimp only [d', p₁', p₂', p₃', B, Q]
          linear_combination Q ^ 2 * heq
        exact ih d'.natDegree hd'deg d' p₁' p₂' p₃' hd'ne rfl heq'

theorem cassels_three_squares :
    ∀ f : K[X],
      IsSumSqOfLength 3 (algebraMap K[X] (RatFunc K) f) →
      IsSumSqOfLength 3 f := by
  intro f ⟨g, hg⟩
  rw [Fin.sum_univ_three] at hg
  have hd0 := RatFunc.denom_ne_zero (g 0)
  have hd1 := RatFunc.denom_ne_zero (g 1)
  have hd2 := RatFunc.denom_ne_zero (g 2)
  set D : K[X] := (g 0).denom * (g 1).denom * (g 2).denom
  have hD : D ≠ 0 := mul_ne_zero (mul_ne_zero hd0 hd1) hd2
  set p₀ : K[X] := (g 0).num * (g 1).denom * (g 2).denom
  set p₁ : K[X] := (g 0).denom * (g 1).num * (g 2).denom
  set p₂ : K[X] := (g 0).denom * (g 1).denom * (g 2).num
  have h0 : algebraMap K[X] (RatFunc K) D * g 0 = algebraMap K[X] (RatFunc K) p₀ := by
    rw [← RatFunc.num_div_denom (g 0)]; simp only [D, p₀, map_mul]
    field_simp [RatFunc.algebraMap_ne_zero hd0]
  have h1 : algebraMap K[X] (RatFunc K) D * g 1 = algebraMap K[X] (RatFunc K) p₁ := by
    rw [← RatFunc.num_div_denom (g 1)]; simp only [D, p₁, map_mul]
    field_simp [RatFunc.algebraMap_ne_zero hd1]
  have h2 : algebraMap K[X] (RatFunc K) D * g 2 = algebraMap K[X] (RatFunc K) p₂ := by
    rw [← RatFunc.num_div_denom (g 2)]; simp only [D, p₂, map_mul]
    field_simp [RatFunc.algebraMap_ne_zero hd2]
  have heq : f * (D * D) = p₀ * p₀ + p₁ * p₁ + p₂ * p₂ := by
    apply RatFunc.algebraMap_injective K
    simp only [map_add, map_mul]
    rw [← h0, ← h1, ← h2]
    linear_combination (algebraMap K[X] (RatFunc K) D * algebraMap K[X] (RatFunc K) D) * hg
  exact cassels_descent f D.natDegree D p₀ p₁ p₂ hD rfl heq

end OMA.Cassels3Sq

theorem OMA.solution : OMA.R_PfisterPythagorasNumber_pfister_problem_variants_lower_bound_R1_H1_R1.H1 :=
  OMA.Cassels3Sq.cassels_three_squares
