import Target

private noncomputable def steinG (b t : ℝ) : ℝ :=
  (silvaSteinHinge b t - silvaSteinHingeMean b) * Real.exp (-t ^ 2 / 2)

private lemma stein_exp_eq (t : ℝ) : Real.exp (-t ^ 2 / 2) = Real.exp (-(1 / 2 : ℝ) * t ^ 2) := by
  congr 1; ring

private lemma stein_hinge_bound (b t : ℝ) :
    |silvaSteinHinge b t - silvaSteinHingeMean b| ≤
      |t| + (|b| + |silvaSteinHingeMean b|) := by
  have h1 : |silvaSteinHinge b t| ≤ |t| + |b| := by
    unfold silvaSteinHinge
    rcases le_total (t - b) 0 with h | h
    · rw [max_eq_right h, abs_zero]; positivity
    · rw [max_eq_left h, abs_of_nonneg h]
      calc t - b ≤ |t - b| := le_abs_self _
        _ ≤ |t| + |b| := abs_sub t b
  calc |silvaSteinHinge b t - silvaSteinHingeMean b|
      ≤ |silvaSteinHinge b t| + |silvaSteinHingeMean b| := abs_sub _ _
    _ ≤ (|t| + |b|) + |silvaSteinHingeMean b| := by linarith
    _ = |t| + (|b| + |silvaSteinHingeMean b|) := by ring

private lemma stein_integrable_exp :
    MeasureTheory.Integrable (fun t : ℝ => Real.exp (-t ^ 2 / 2)) MeasureTheory.volume := by
  have h := integrable_exp_neg_mul_sq (b := (1 / 2 : ℝ)) (by norm_num)
  simpa only [stein_exp_eq] using h

private lemma stein_integrable_mul_exp :
    MeasureTheory.Integrable (fun t : ℝ => t * Real.exp (-t ^ 2 / 2)) MeasureTheory.volume := by
  have h := integrable_mul_exp_neg_mul_sq (b := (1 / 2 : ℝ)) (by norm_num)
  simpa only [stein_exp_eq] using h

private lemma stein_integrable_hinge_exp (b : ℝ) :
    MeasureTheory.Integrable (fun t : ℝ => silvaSteinHinge b t * Real.exp (-t ^ 2 / 2))
      MeasureTheory.volume := by
  have hdom : MeasureTheory.Integrable
      (fun t : ℝ => |t| * Real.exp (-t ^ 2 / 2) + |b| * Real.exp (-t ^ 2 / 2))
      MeasureTheory.volume := by
    have h1 : MeasureTheory.Integrable (fun t : ℝ => |t| * Real.exp (-t ^ 2 / 2))
        MeasureTheory.volume := by
      have hn := stein_integrable_mul_exp.norm
      refine hn.congr (Filter.Eventually.of_forall fun t => ?_)
      simp [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact h1.add (stein_integrable_exp.const_mul |b|)
  refine hdom.mono' ?_ (Filter.Eventually.of_forall fun t => ?_)
  · exact (((continuous_id.sub continuous_const).max continuous_const).mul
      (Real.continuous_exp.comp ((continuous_pow 2).neg.div_const 2))).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have h1 : |silvaSteinHinge b t| ≤ |t| + |b| := by
      unfold silvaSteinHinge
      rcases le_total (t - b) 0 with h | h
      · rw [max_eq_right h, abs_zero]; positivity
      · rw [max_eq_left h, abs_of_nonneg h]
        calc t - b ≤ |t - b| := le_abs_self _
          _ ≤ |t| + |b| := abs_sub t b
    have hpos : 0 ≤ Real.exp (-t ^ 2 / 2) := le_of_lt (Real.exp_pos _)
    calc |silvaSteinHinge b t| * Real.exp (-t ^ 2 / 2)
        ≤ (|t| + |b|) * Real.exp (-t ^ 2 / 2) := mul_le_mul_of_nonneg_right h1 hpos
      _ = |t| * Real.exp (-t ^ 2 / 2) + |b| * Real.exp (-t ^ 2 / 2) := by ring

private lemma stein_integrable_g (b : ℝ) :
    MeasureTheory.Integrable (steinG b) MeasureTheory.volume := by
  have h1 := stein_integrable_hinge_exp b
  have h2 := stein_integrable_exp.const_mul (silvaSteinHingeMean b)
  refine (h1.sub h2).congr (Filter.Eventually.of_forall fun t => ?_)
  dsimp [steinG]; ring

private lemma stein_continuous_g (b : ℝ) : Continuous (steinG b) := by
  unfold steinG silvaSteinHinge
  exact (((continuous_id.sub continuous_const).max continuous_const).sub continuous_const).mul
    (Real.continuous_exp.comp ((continuous_pow 2).neg.div_const 2))

private lemma stein_integral_g_eq_zero (b : ℝ) :
    MeasureTheory.integral MeasureTheory.volume (steinG b) = 0 := by
  have hpdf_eq : ∀ t : ℝ,
      ProbabilityTheory.gaussianPDFReal 0 1 t =
        (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-t ^ 2 / 2) := by
    intro t
    rw [ProbabilityTheory.gaussianPDFReal_def]
    simp
  have h1 : MeasureTheory.integral MeasureTheory.volume
      (fun t : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-t ^ 2 / 2)) = 1 := by
    have h := ProbabilityTheory.integral_gaussianPDFReal_eq_one (μ := (0 : ℝ)) (v := (1 : NNReal)) (by norm_num)
    simpa only [hpdf_eq] using h
  have hmean : silvaSteinHingeMean b =
      MeasureTheory.integral MeasureTheory.volume
        (fun t : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * (silvaSteinHinge b t * Real.exp (-t ^ 2 / 2))) := by
    unfold silvaSteinHingeMean
    rw [ProbabilityTheory.gaussianReal_of_var_ne_zero (0 : ℝ) (by norm_num : (1 : NNReal) ≠ 0)]
    rw [integral_withDensity_eq_integral_toReal_smul
      (ProbabilityTheory.measurable_gaussianPDF 0 1)
      (Filter.Eventually.of_forall fun t => ProbabilityTheory.gaussianPDF_lt_top)]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    rw [ProbabilityTheory.gaussianPDF_def]; dsimp only; rw [ENNReal.toReal_ofReal (ProbabilityTheory.gaussianPDFReal_nonneg 0 1 t),
      hpdf_eq t, smul_eq_mul]
    ring
  rw [MeasureTheory.integral_const_mul] at h1 hmean
  have hexp_int : MeasureTheory.integral MeasureTheory.volume (fun t : ℝ => Real.exp (-t ^ 2 / 2)) =
      Real.sqrt (2 * Real.pi) := by
    have h := congrArg (fun z => Real.sqrt (2 * Real.pi) * z) h1
    rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr (by positivity))), one_mul, mul_one] at h
    exact h
  have hhinge_int : MeasureTheory.integral MeasureTheory.volume
      (fun t : ℝ => silvaSteinHinge b t * Real.exp (-t ^ 2 / 2)) =
      silvaSteinHingeMean b * Real.sqrt (2 * Real.pi) := by
    have h := congrArg (fun z => Real.sqrt (2 * Real.pi) * z) hmean
    rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr (by positivity))), one_mul] at h
    linarith
  have hsub : MeasureTheory.integral MeasureTheory.volume (steinG b) =
      MeasureTheory.integral MeasureTheory.volume
        (fun t : ℝ => silvaSteinHinge b t * Real.exp (-t ^ 2 / 2)) -
      silvaSteinHingeMean b *
        MeasureTheory.integral MeasureTheory.volume (fun t : ℝ => Real.exp (-t ^ 2 / 2)) := by
    rw [← MeasureTheory.integral_const_mul,
      ← MeasureTheory.integral_sub (stein_integrable_hinge_exp b)
        (stein_integrable_exp.const_mul (silvaSteinHingeMean b))]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    dsimp [steinG]; ring
  rw [hsub, hhinge_int, hexp_int]
  ring

private lemma stein_Iic_eq_neg_Ioi (b x : ℝ) :
    (MeasureTheory.integral (MeasureTheory.volume.restrict (Set.Iic x)) (steinG b)) =
      -(MeasureTheory.integral (MeasureTheory.volume.restrict (Set.Ioi x)) (steinG b)) := by
  have hint := stein_integrable_g b
  have hunion :
      (MeasureTheory.integral (MeasureTheory.volume.restrict (Set.Iic x ∪ Set.Ioi x)) (steinG b)) =
      (MeasureTheory.integral (MeasureTheory.volume.restrict (Set.Iic x)) (steinG b)) +
      (MeasureTheory.integral (MeasureTheory.volume.restrict (Set.Ioi x)) (steinG b)) :=
    MeasureTheory.setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hint.integrableOn hint.integrableOn
  rw [Set.Iic_union_Ioi, MeasureTheory.Measure.restrict_univ, stein_integral_g_eq_zero b] at hunion
  linarith

private lemma stein_Iic_eq_add_interval (b x : ℝ) :
    (MeasureTheory.integral (MeasureTheory.volume.restrict (Set.Iic x)) (steinG b)) =
      (MeasureTheory.integral (MeasureTheory.volume.restrict (Set.Iic 0)) (steinG b)) +
        intervalIntegral (steinG b) 0 x MeasureTheory.volume := by
  have hint := stein_integrable_g b
  rcases le_total 0 x with hx | hx
  · rw [intervalIntegral.integral_of_le hx]
    have hdisj : Disjoint (Set.Iic (0 : ℝ)) (Set.Ioc 0 x) := by
      rw [Set.disjoint_left]; intro t ht1 ht2; exact not_lt_of_ge ht1 ht2.1
    have hunion : Set.Iic (0 : ℝ) ∪ Set.Ioc 0 x = Set.Iic x := Set.Iic_union_Ioc_eq_Iic hx
    rw [← hunion, MeasureTheory.setIntegral_union hdisj measurableSet_Ioc
      hint.integrableOn hint.integrableOn]
  · rw [intervalIntegral.integral_of_ge hx]
    have hdisj : Disjoint (Set.Iic x) (Set.Ioc x 0) := by
      rw [Set.disjoint_left]; intro t ht1 ht2; exact not_lt_of_ge ht1 ht2.1
    have hunion : Set.Iic x ∪ Set.Ioc x 0 = Set.Iic 0 := Set.Iic_union_Ioc_eq_Iic hx
    have hadd := MeasureTheory.setIntegral_union hdisj measurableSet_Ioc
      hint.integrableOn hint.integrableOn
    rw [hunion] at hadd
    linarith

private lemma stein_hasDerivAt_Iic (b x : ℝ) :
    HasDerivAt (fun u => MeasureTheory.integral (MeasureTheory.volume.restrict (Set.Iic u)) (steinG b))
      (steinG b x) x := by
  have hfun : (fun u => MeasureTheory.integral (MeasureTheory.volume.restrict (Set.Iic u)) (steinG b)) =
      (fun u => (MeasureTheory.integral (MeasureTheory.volume.restrict (Set.Iic 0)) (steinG b)) +
        intervalIntegral (steinG b) 0 u MeasureTheory.volume) := by
    ext u; exact stein_Iic_eq_add_interval b u
  rw [hfun]
  have hd : HasDerivAt (fun u => intervalIntegral (steinG b) 0 u MeasureTheory.volume) (steinG b x) x :=
    intervalIntegral.integral_hasDerivAt_right
      (stein_integrable_g b).intervalIntegrable
      ((stein_continuous_g b).stronglyMeasurable.stronglyMeasurableAtFilter)
      ((stein_continuous_g b).continuousAt)
  simpa using hd.const_add (MeasureTheory.integral (MeasureTheory.volume.restrict (Set.Iic 0)) (steinG b))

private lemma stein_hasDerivAt_sol (b x : ℝ) :
    HasDerivAt (silvaSteinSolution b)
      (x * silvaSteinSolution b x + (silvaSteinHinge b x - silvaSteinHingeMean b)) x := by
  have hexp : HasDerivAt (fun u : ℝ => Real.exp (u ^ 2 / 2)) (x * Real.exp (x ^ 2 / 2)) x := by
    have h1 : HasDerivAt (fun u : ℝ => u ^ 2 / 2) x x := by
      have h2 := (hasDerivAt_pow 2 x).div_const 2
      simpa using h2
    have h3 := h1.exp
    simpa [mul_comm] using h3
  have hF := stein_hasDerivAt_Iic b x
  have hprod := hexp.mul hF
  have hsol : ((fun u : ℝ => Real.exp (u ^ 2 / 2)) *
      (fun u => MeasureTheory.integral (MeasureTheory.volume.restrict (Set.Iic u)) (steinG b))) =
      silvaSteinSolution b := by
    ext u; rfl
  rw [hsol] at hprod
  convert hprod using 1
  unfold silvaSteinSolution steinG
  have hmul : Real.exp (x ^ 2 / 2) * Real.exp (-x ^ 2 / 2) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  calc x * (Real.exp (x ^ 2 / 2) *
        MeasureTheory.integral (MeasureTheory.volume.restrict (Set.Iic x)) (steinG b)) +
      (silvaSteinHinge b x - silvaSteinHingeMean b)
      = x * Real.exp (x ^ 2 / 2) *
        MeasureTheory.integral (MeasureTheory.volume.restrict (Set.Iic x)) (steinG b) +
      (silvaSteinHinge b x - silvaSteinHingeMean b) *
        (Real.exp (x ^ 2 / 2) * Real.exp (-x ^ 2 / 2)) := by rw [hmul, mul_one]; ring
    _ = x * Real.exp (x ^ 2 / 2) *
        MeasureTheory.integral (MeasureTheory.volume.restrict (Set.Iic x)) (steinG b) +
      Real.exp (x ^ 2 / 2) * ((silvaSteinHinge b x - silvaSteinHingeMean b) * Real.exp (-x ^ 2 / 2)) := by
        ring

private lemma stein_tendsto_exp_atTop :
    Filter.Tendsto (fun t : ℝ => Real.exp (-t ^ 2 / 2)) Filter.atTop (nhds 0) := by
  refine Real.tendsto_exp_atBot.comp ?_
  rw [Filter.tendsto_atBot]
  intro M
  filter_upwards [Filter.eventually_ge_atTop (max 1 (2 * |M|))] with t ht
  have ht1 : 1 ≤ t := le_trans (le_max_left _ _) ht
  have ht2 : 2 * |M| ≤ t := le_trans (le_max_right _ _) ht
  have hsq : t ≤ t ^ 2 := by nlinarith
  have hM : -|M| ≤ M := neg_abs_le M
  linarith

private lemma stein_tendsto_exp_atBot :
    Filter.Tendsto (fun t : ℝ => Real.exp (-t ^ 2 / 2)) Filter.atBot (nhds 0) := by
  have h := stein_tendsto_exp_atTop.comp Filter.tendsto_neg_atBot_atTop
  refine h.congr fun t => ?_
  simp

private lemma stein_integral_Iic_neg_mul_exp (x : ℝ) :
    MeasureTheory.integral (MeasureTheory.volume.restrict (Set.Iic x))
      (fun t : ℝ => -t * Real.exp (-t ^ 2 / 2)) = Real.exp (-x ^ 2 / 2) := by
  have hcont : ContinuousWithinAt (fun t : ℝ => Real.exp (-t ^ 2 / 2)) (Set.Iic x) x :=
    (Real.continuous_exp.comp ((continuous_pow 2).neg.div_const 2)).continuousWithinAt
  have hderiv : ∀ t ∈ Set.Iio x,
      HasDerivAt (fun u : ℝ => Real.exp (-u ^ 2 / 2)) (-t * Real.exp (-t ^ 2 / 2)) t := by
    intro t _
    have h1 : HasDerivAt (fun u : ℝ => -u ^ 2 / 2) (-t) t := by
      have h2 := ((hasDerivAt_pow 2 t).neg).div_const 2
      convert h2 using 1
      ring
    simpa [mul_comm] using h1.exp
  have hint : MeasureTheory.IntegrableOn (fun t : ℝ => -t * Real.exp (-t ^ 2 / 2))
      (Set.Iic x) MeasureTheory.volume := by
    have h := stein_integrable_mul_exp.neg
    refine h.integrableOn.congr_fun (fun t _ => by dsimp; ring) measurableSet_Iic
  have hres := MeasureTheory.integral_Iic_of_hasDerivAt_of_tendsto hcont hderiv hint stein_tendsto_exp_atBot
  simpa using hres

private lemma stein_integral_Ioi_mul_exp (x : ℝ) :
    MeasureTheory.integral (MeasureTheory.volume.restrict (Set.Ioi x))
      (fun t : ℝ => t * Real.exp (-t ^ 2 / 2)) = Real.exp (-x ^ 2 / 2) := by
  have hcont : ContinuousWithinAt (fun t : ℝ => -Real.exp (-t ^ 2 / 2)) (Set.Ici x) x :=
    (Real.continuous_exp.comp ((continuous_pow 2).neg.div_const 2)).neg.continuousWithinAt
  have hderiv : ∀ t ∈ Set.Ioi x,
      HasDerivAt (fun u : ℝ => -Real.exp (-u ^ 2 / 2)) (t * Real.exp (-t ^ 2 / 2)) t := by
    intro t _
    have h1 : HasDerivAt (fun u : ℝ => -u ^ 2 / 2) (-t) t := by
      have h2 := ((hasDerivAt_pow 2 t).neg).div_const 2
      convert h2 using 1
      ring
    have h2 := h1.exp.neg
    convert h2 using 1; ring
  have hint : MeasureTheory.IntegrableOn (fun t : ℝ => t * Real.exp (-t ^ 2 / 2))
      (Set.Ioi x) MeasureTheory.volume :=
    stein_integrable_mul_exp.integrableOn
  have htend : Filter.Tendsto (fun t : ℝ => -Real.exp (-t ^ 2 / 2)) Filter.atTop (nhds 0) := by
    simpa using stein_tendsto_exp_atTop.neg
  have hres := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hint htend
  simpa using hres

theorem wishpool_solution : wishpool_target_prop := by
  intro b
  refine ⟨?_, ?_, ?_⟩
  · let C : ℝ := 1 + |b| + |silvaSteinHingeMean b|
    have hC : 0 ≤ C := by dsimp [C]; positivity
    let B : ℝ := max C (Real.exp (1 / 2) *
      MeasureTheory.integral MeasureTheory.volume (fun t => |steinG b t|))
    have hB : 0 ≤ B := le_trans hC (le_max_left _ _)
    refine ⟨B, hB, fun x => ?_⟩
    by_cases hx1 : x ≤ -1
    · have hle : |MeasureTheory.integral (MeasureTheory.volume.restrict (Set.Iic x)) (steinG b)| ≤
          C * Real.exp (-x ^ 2 / 2) := by
        have h1 : |MeasureTheory.integral (MeasureTheory.volume.restrict (Set.Iic x)) (steinG b)| ≤
            MeasureTheory.integral (MeasureTheory.volume.restrict (Set.Iic x)) (fun t => |steinG b t|) := by
          simpa [Real.norm_eq_abs] using
            MeasureTheory.norm_integral_le_integral_norm
              (f := steinG b) (μ := MeasureTheory.volume.restrict (Set.Iic x))
        have h2 : MeasureTheory.integral (MeasureTheory.volume.restrict (Set.Iic x)) (fun t => |steinG b t|) ≤
            MeasureTheory.integral (MeasureTheory.volume.restrict (Set.Iic x))
              (fun t => C * (-t * Real.exp (-t ^ 2 / 2))) := by
          refine MeasureTheory.setIntegral_mono_on
            (stein_integrable_g b).norm.integrableOn
            ((stein_integrable_mul_exp.neg.const_mul C).integrableOn.congr_fun
              (fun t _ => by dsimp; ring) measurableSet_Iic)
            measurableSet_Iic fun t ht => ?_
          have ht1 : t ≤ -1 := le_trans ht hx1
          have hnt : 1 ≤ -t := by linarith
          have habst : |t| = -t := abs_of_nonpos (by linarith)
          dsimp [steinG]
          rw [abs_mul, abs_of_pos (Real.exp_pos _)]
          have hhb := stein_hinge_bound b t
          have hpos : 0 ≤ Real.exp (-t ^ 2 / 2) := le_of_lt (Real.exp_pos _)
          have hcoeff : |silvaSteinHinge b t - silvaSteinHingeMean b| ≤ C * (-t) := by
            dsimp [C]
            rw [habst] at hhb
            nlinarith [abs_nonneg b, abs_nonneg (silvaSteinHingeMean b)]
          calc |silvaSteinHinge b t - silvaSteinHingeMean b| * Real.exp (-t ^ 2 / 2)
              ≤ (C * (-t)) * Real.exp (-t ^ 2 / 2) := mul_le_mul_of_nonneg_right hcoeff hpos
            _ = C * (-t * Real.exp (-t ^ 2 / 2)) := by ring
        rw [MeasureTheory.integral_const_mul, stein_integral_Iic_neg_mul_exp x] at h2
        exact le_trans h1 h2
      unfold silvaSteinSolution
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      have hmul : Real.exp (x ^ 2 / 2) * Real.exp (-x ^ 2 / 2) = 1 := by
        rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
      calc Real.exp (x ^ 2 / 2) *
            |MeasureTheory.integral (MeasureTheory.volume.restrict (Set.Iic x)) (steinG b)|
          ≤ Real.exp (x ^ 2 / 2) * (C * Real.exp (-x ^ 2 / 2)) :=
            mul_le_mul_of_nonneg_left hle (le_of_lt (Real.exp_pos _))
        _ = C * (Real.exp (x ^ 2 / 2) * Real.exp (-x ^ 2 / 2)) := by ring
        _ = C := by rw [hmul, mul_one]
        _ ≤ B := le_max_left _ _
    · by_cases hx2 : 1 ≤ x
      · have hle : |MeasureTheory.integral (MeasureTheory.volume.restrict (Set.Iic x)) (steinG b)| ≤
            C * Real.exp (-x ^ 2 / 2) := by
          rw [stein_Iic_eq_neg_Ioi b x, abs_neg]
          have h1 : |MeasureTheory.integral (MeasureTheory.volume.restrict (Set.Ioi x)) (steinG b)| ≤
              MeasureTheory.integral (MeasureTheory.volume.restrict (Set.Ioi x)) (fun t => |steinG b t|) := by
            simpa [Real.norm_eq_abs] using
              MeasureTheory.norm_integral_le_integral_norm
                (f := steinG b) (μ := MeasureTheory.volume.restrict (Set.Ioi x))
          have h2 : MeasureTheory.integral (MeasureTheory.volume.restrict (Set.Ioi x)) (fun t => |steinG b t|) ≤
              MeasureTheory.integral (MeasureTheory.volume.restrict (Set.Ioi x))
                (fun t => C * (t * Real.exp (-t ^ 2 / 2))) := by
            refine MeasureTheory.setIntegral_mono_on
              (stein_integrable_g b).norm.integrableOn
              (stein_integrable_mul_exp.const_mul C).integrableOn
              measurableSet_Ioi fun t ht => ?_
            have ht1 : 1 ≤ t := le_trans hx2 (le_of_lt ht)
            have habst : |t| = t := abs_of_nonneg (by linarith)
            dsimp [steinG]
            rw [abs_mul, abs_of_pos (Real.exp_pos _)]
            have hhb := stein_hinge_bound b t
            have hpos : 0 ≤ Real.exp (-t ^ 2 / 2) := le_of_lt (Real.exp_pos _)
            have hcoeff : |silvaSteinHinge b t - silvaSteinHingeMean b| ≤ C * t := by
              dsimp [C]
              rw [habst] at hhb
              nlinarith [abs_nonneg b, abs_nonneg (silvaSteinHingeMean b)]
            calc |silvaSteinHinge b t - silvaSteinHingeMean b| * Real.exp (-t ^ 2 / 2)
                ≤ (C * t) * Real.exp (-t ^ 2 / 2) := mul_le_mul_of_nonneg_right hcoeff hpos
              _ = C * (t * Real.exp (-t ^ 2 / 2)) := by ring
          rw [MeasureTheory.integral_const_mul, stein_integral_Ioi_mul_exp x] at h2
          exact le_trans h1 h2
        unfold silvaSteinSolution
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        have hmul : Real.exp (x ^ 2 / 2) * Real.exp (-x ^ 2 / 2) = 1 := by
          rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
        calc Real.exp (x ^ 2 / 2) *
              |MeasureTheory.integral (MeasureTheory.volume.restrict (Set.Iic x)) (steinG b)|
            ≤ Real.exp (x ^ 2 / 2) * (C * Real.exp (-x ^ 2 / 2)) :=
              mul_le_mul_of_nonneg_left hle (le_of_lt (Real.exp_pos _))
          _ = C * (Real.exp (x ^ 2 / 2) * Real.exp (-x ^ 2 / 2)) := by ring
          _ = C := by rw [hmul, mul_one]
          _ ≤ B := le_max_left _ _
      · push Not at hx1 hx2
        have hsq : x ^ 2 / 2 ≤ 1 / 2 := by nlinarith
        have hexp : Real.exp (x ^ 2 / 2) ≤ Real.exp (1 / 2) := Real.exp_le_exp.mpr hsq
        have h1 : |MeasureTheory.integral (MeasureTheory.volume.restrict (Set.Iic x)) (steinG b)| ≤
            MeasureTheory.integral MeasureTheory.volume (fun t => |steinG b t|) := by
          calc |MeasureTheory.integral (MeasureTheory.volume.restrict (Set.Iic x)) (steinG b)|
              ≤ MeasureTheory.integral (MeasureTheory.volume.restrict (Set.Iic x)) (fun t => |steinG b t|) := by
                simpa [Real.norm_eq_abs] using
                  MeasureTheory.norm_integral_le_integral_norm
                    (f := steinG b) (μ := MeasureTheory.volume.restrict (Set.Iic x))
            _ ≤ MeasureTheory.integral MeasureTheory.volume (fun t => |steinG b t|) :=
                MeasureTheory.setIntegral_le_integral (stein_integrable_g b).norm
                  (Filter.Eventually.of_forall fun t => abs_nonneg _)
        have h2 : 0 ≤ MeasureTheory.integral MeasureTheory.volume (fun t => |steinG b t|) :=
          MeasureTheory.integral_nonneg fun t => abs_nonneg _
        unfold silvaSteinSolution
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        calc Real.exp (x ^ 2 / 2) *
              |MeasureTheory.integral (MeasureTheory.volume.restrict (Set.Iic x)) (steinG b)|
            ≤ Real.exp (1 / 2) * MeasureTheory.integral MeasureTheory.volume (fun t => |steinG b t|) :=
              mul_le_mul hexp h1 (abs_nonneg _) (le_of_lt (Real.exp_pos _))
          _ ≤ B := le_max_right _ _
  · exact fun x => (stein_hasDerivAt_sol b x).differentiableAt
  · intro x
    rw [(stein_hasDerivAt_sol b x).deriv]
    ring
