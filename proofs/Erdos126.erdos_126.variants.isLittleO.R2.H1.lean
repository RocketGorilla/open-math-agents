import OMAReductions.R_Erdos126_erdos_126_variants_isLittleO_R2

-- Problem: Erdos126.erdos_126.variants.isLittleO.R2.H1
-- Credit: @RocketGorilla

open Filter Asymptotics in
theorem OMA.solution : OMA.R_Erdos126_erdos_126_variants_isLittleO_R2.H1 := by
  intro hint f hf
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  set m : ℕ := Nat.ceil (1 / c) + 1
  have hm_pos : 0 < m := Nat.succ_pos _
  have hm_gt : 1 / c < (m : ℝ) := by
    have h1 : 1 / c ≤ (Nat.ceil (1 / c) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (1 / c) : ℝ) < (m : ℝ) := by exact_mod_cast Nat.lt_succ_self _
    linarith
  obtain ⟨N, hN⟩ := hint f hf m hm_pos
  filter_upwards [eventually_ge_atTop (max N 2)] with n hn
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
  have hpow : ((n ^ (m * f n) : ℕ) : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) := by
    exact_mod_cast hN n hnN
  push_cast at hpow
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  have hlog2 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9
    norm_num at this ⊢
    linarith
  have hlog_ineq : ((m * f n : ℕ) : ℝ) * Real.log (n : ℝ) ≤ (n : ℝ) * Real.log 2 := by
    have h1 : Real.log ((n : ℝ) ^ (m * f n)) ≤ Real.log ((2 : ℝ) ^ n) :=
      Real.log_le_log (pow_pos hn_pos _) hpow
    rwa [Real.log_pow, Real.log_pow] at h1
  have hfn_le : (m : ℝ) * (f n : ℝ) * Real.log (n : ℝ) ≤ (n : ℝ) := by
    push_cast at hlog_ineq
    have h2 : (n : ℝ) * Real.log 2 ≤ (n : ℝ) * 1 :=
      mul_le_mul_of_nonneg_left hlog2.le hn_pos.le
    linarith
  have hm_Rpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  have hcm : 1 ≤ c * (m : ℝ) := by
    have := (div_lt_iff₀ hc).mp hm_gt
    linarith
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  rw [mul_div_assoc', le_div_iff₀ hlog_pos]
  have h3 : (m : ℝ) * ((f n : ℝ) * Real.log (n : ℝ)) ≤ (m : ℝ) * (c * (n : ℝ)) := by
    have h4 : (n : ℝ) ≤ c * (m : ℝ) * (n : ℝ) := by nlinarith
    linarith
  nlinarith
