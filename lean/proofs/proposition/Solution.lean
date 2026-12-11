import Mathlib
import Target

/-!
Write a(n) = Σ_{d ∣ n} F(2d-1). The term d = n gives a(n) ≥ F(2n-1). Every proper divisor d of n
satisfies 1 ≤ d ≤ ⌊n/2⌋, and Σ_{d=1}^{m} F(2d-1) = F(2m), so a(n) - F(2n-1) ≤ F(2⌊n/2⌋) ≤ F(n).
Since F(2n-1) = F(n)^2 + F(n-1)^2 ≥ F(n)^2, this gives 0 ≤ a(n)/F(2n-1) - 1 ≤ 1/F(n).
Hence a(n)/F(2n-1) → 1, and with Binet's formula F(k) = (φ^k - ψ^k)/√5 this gives
a(n) ~ φ^(2n-1)/√5. The ratio a(n)/a(n-1) is then asymptotic to φ^(2n-1)/φ^(2n-3) = φ^2.
-/

open Filter Topology Asymptotics

theorem a130095_fib_pos {k : ℕ} (hk : 1 ≤ k) : 0 < Nat.fib k := Nat.fib_pos.mpr (by omega)

theorem a130095_sum_odd_fib (m : ℕ) :
    ∑ d ∈ Finset.Icc 1 m, Nat.fib (2 * d - 1) = Nat.fib (2 * m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, show 2 * (m + 1) - 1 = 2 * m + 1 by omega,
      show 2 * (m + 1) = 2 * m + 2 by ring, Nat.fib_add_two]

theorem a130095_ge (n : ℕ) (hn : 1 ≤ n) : Nat.fib (2 * n - 1) ≤ a130095 n :=
  Finset.single_le_sum (f := fun d => Nat.fib (2 * d - 1)) (fun _ _ => Nat.zero_le _)
    (Nat.mem_divisors_self n (by omega))

theorem a130095_excess (n : ℕ) (hn : 1 ≤ n) :
    a130095 n - Nat.fib (2 * n - 1) ≤ Nat.fib (2 * (n / 2)) := by
  rw [a130095, ← Nat.cons_self_properDivisors (by omega : n ≠ 0), Finset.sum_cons,
    Nat.add_sub_cancel_left, ← a130095_sum_odd_fib (n / 2)]
  apply Finset.sum_le_sum_of_subset
  intro d hd
  rw [Nat.mem_properDivisors] at hd
  obtain ⟨⟨m, hm⟩, hlt⟩ := hd
  have hd0 : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h | h
    · subst h
      omega
    · exact h
  have hm2 : 2 ≤ m := by
    have h1 : d * 1 < d * m := by rw [mul_one]; omega
    have h2 := Nat.lt_of_mul_lt_mul_left h1
    omega
  rw [Finset.mem_Icc]
  refine ⟨hd0, ?_⟩
  rw [Nat.le_div_iff_mul_le (by norm_num)]
  calc d * 2 ≤ d * m := Nat.mul_le_mul_left d hm2
    _ = n := hm.symm

theorem a130095_ratio_bound (n : ℕ) (hn : 1 ≤ n) :
    (a130095 n : ℝ) / (Nat.fib (2 * n - 1) : ℝ) - 1 ≤ 1 / (Nat.fib n : ℝ) := by
  have hB := a130095_fib_pos (k := 2 * n - 1) (by omega)
  have hC := a130095_fib_pos hn
  have hAB := a130095_ge n hn
  have hsq : Nat.fib n * Nat.fib n ≤ Nat.fib (2 * n - 1) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega, Nat.fib_two_mul_add_one, ← sq]
    exact Nat.le_add_right _ _
  have hnat : (a130095 n - Nat.fib (2 * n - 1)) * Nat.fib n ≤ Nat.fib (2 * n - 1) := by
    calc (a130095 n - Nat.fib (2 * n - 1)) * Nat.fib n ≤ Nat.fib n * Nat.fib n :=
          Nat.mul_le_mul_right _ ((a130095_excess n hn).trans (Nat.fib_mono (by omega)))
      _ ≤ _ := hsq
  have hcast : ((a130095 n : ℝ) - (Nat.fib (2 * n - 1) : ℝ)) * (Nat.fib n : ℝ) ≤
      (Nat.fib (2 * n - 1) : ℝ) := by
    have h := (Nat.cast_le (α := ℝ)).mpr hnat
    push_cast [Nat.cast_sub hAB] at h
    exact h
  have hBr : (0 : ℝ) < Nat.fib (2 * n - 1) := by exact_mod_cast hB
  have hCr : (0 : ℝ) < Nat.fib n := by exact_mod_cast hC
  rw [div_sub_one hBr.ne', div_le_div_iff₀ hBr hCr, one_mul]
  exact hcast

theorem a130095_one_le (n : ℕ) (hn : 1 ≤ n) :
    (1 : ℝ) ≤ (a130095 n : ℝ) / (Nat.fib (2 * n - 1) : ℝ) := by
  have hBr : (0 : ℝ) < Nat.fib (2 * n - 1) := by
    exact_mod_cast a130095_fib_pos (k := 2 * n - 1) (by omega)
  exact (one_le_div hBr).mpr (by exact_mod_cast a130095_ge n hn)

theorem a130095_fib_tendsto : Tendsto (fun n => (Nat.fib n : ℝ)) atTop atTop := by
  have h1 : Tendsto (fun n => Nat.fib (n + 2)) atTop atTop :=
    Nat.fib_add_two_strictMono.tendsto_atTop
  have h2 : Tendsto Nat.fib atTop atTop := (tendsto_add_atTop_iff_nat 2).mp h1
  exact tendsto_natCast_atTop_atTop.comp h2

theorem a130095_ratio_tendsto :
    Tendsto (fun n => (a130095 n : ℝ) / (Nat.fib (2 * n - 1) : ℝ)) atTop (𝓝 1) := by
  have hinv := a130095_fib_tendsto.inv_tendsto_atTop
  have hup : Tendsto (fun n => 1 + 1 / (Nat.fib n : ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hinv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact a130095_one_le n hn
  · filter_upwards [eventually_ge_atTop 1] with n hn
    linarith [a130095_ratio_bound n hn]

theorem a130095_geom_tendsto :
    Tendsto (fun n : ℕ => (1 : ℝ) - (Real.goldenConj / Real.goldenRatio) ^ (2 * n - 1))
      atTop (𝓝 1) := by
  have h₂ := tendsto_pow_atTop_nhds_zero_of_abs_lt_one
    (r := Real.goldenConj / Real.goldenRatio) (by
      rw [abs_div, div_lt_one (abs_pos.mpr Real.goldenRatio_ne_zero),
        abs_of_pos Real.goldenRatio_pos, abs_lt]
      constructor
      · linarith [Real.neg_one_lt_goldenConj, Real.one_lt_goldenRatio]
      · linarith [Real.goldenConj_neg, Real.goldenRatio_pos])
  have hk : Tendsto (fun n : ℕ => 2 * n - 1) atTop atTop :=
    tendsto_atTop_atTop.2 fun b => ⟨b + 1, fun n hn => by omega⟩
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (h₂.comp hk)

theorem a130095_equiv :
    IsEquivalent atTop (fun n : ℕ => (a130095 n : ℝ))
      (fun n : ℕ => Real.goldenRatio ^ ((2 * (n : ℤ)) - 1) / Real.sqrt 5) := by
  apply isEquivalent_of_tendsto_one
  have hprod := a130095_ratio_tendsto.mul a130095_geom_tendsto
  rw [mul_one] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  simp only [Pi.div_apply]
  have hk : (2 * (n : ℤ) - 1) = ((2 * n - 1 : ℕ) : ℤ) := by omega
  rw [hk, zpow_natCast]
  have hF : (Nat.fib (2 * n - 1) : ℝ) =
      (Real.goldenRatio ^ (2 * n - 1) - Real.goldenConj ^ (2 * n - 1)) / Real.sqrt 5 :=
    Real.coe_fib_eq _
  have hFne : (Nat.fib (2 * n - 1) : ℝ) ≠ 0 := by
    exact_mod_cast (a130095_fib_pos (k := 2 * n - 1) (by omega)).ne'
  have h5 : Real.sqrt 5 ≠ 0 := by positivity
  have hφ : Real.goldenRatio ^ (2 * n - 1) ≠ 0 := pow_ne_zero _ Real.goldenRatio_ne_zero
  have hdiff : Real.goldenRatio ^ (2 * n - 1) - Real.goldenConj ^ (2 * n - 1) ≠ 0 := by
    intro h
    apply hFne
    rw [hF, h, zero_div]
  rw [hF, div_pow Real.goldenConj Real.goldenRatio (2 * n - 1)]
  generalize Real.goldenRatio ^ (2 * n - 1) = A at hφ hdiff ⊢
  generalize Real.goldenConj ^ (2 * n - 1) = B at hdiff ⊢
  generalize Real.sqrt 5 = s at h5 ⊢
  field_simp

theorem a130095_ratio_limit :
    Tendsto (fun n : ℕ => (a130095 n : ℝ) / (a130095 (n - 1) : ℝ)) atTop
      (𝓝 (Real.goldenRatio ^ 2)) := by
  have hE := a130095_equiv
  have hE' := hE.comp_tendsto (tendsto_sub_atTop_nat 1)
  refine (hE.div hE').symm.tendsto_nhds ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  show Real.goldenRatio ^ 2 =
    (Real.goldenRatio ^ (2 * (n : ℤ) - 1) / Real.sqrt 5) /
      (Real.goldenRatio ^ (2 * ((n - 1 : ℕ) : ℤ) - 1) / Real.sqrt 5)
  have he : 2 * (n : ℤ) - 1 = 2 + (2 * ((n - 1 : ℕ) : ℤ) - 1) := by omega
  have hne : Real.goldenRatio ^ (2 * ((n - 1 : ℕ) : ℤ) - 1) ≠ 0 :=
    zpow_ne_zero _ Real.goldenRatio_ne_zero
  have h5 : Real.sqrt 5 ≠ 0 := by positivity
  rw [he, zpow_add₀ Real.goldenRatio_ne_zero, zpow_ofNat]
  field_simp

theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨fun n hn => ⟨a130095_ge n hn, a130095_excess n hn, Nat.fib_mono (by omega), ?_,
    a130095_ratio_bound n hn⟩, a130095_equiv, a130095_ratio_limit, ?_, ?_⟩
  · linarith [a130095_one_le n hn]
  · intro n hn
    have h1 := a130095_ge (n - 1) (by omega)
    have h2 := a130095_fib_pos (k := 2 * (n - 1) - 1) (by omega)
    exact Nat.cast_ne_zero.mpr (by omega)
  · intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp a130095_ratio_limit ε hε
    refine ⟨max N 2, le_max_right _ _, fun n hn => ?_⟩
    have h := hN n (le_trans (le_max_left _ _) hn)
    rwa [Real.dist_eq] at h
