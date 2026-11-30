module

public import NonzeroQFT.AngularPhysicalBounds
public import NonzeroQFT.AngularPhysicalBoundsFoldTrace
public import NonzeroQFT.AngularPhysicalBoundsNormal

/-! The height estimate (A48) for the actual sorted Ising correlation: the real
trace of the dyadic cutoff limit identifies the prescribed strip function at both
signed imaginary heights. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.InsertionOS

open NonzeroQFT Filter Complex Set OsterwalderSchraderAxiom
open scoped Topology

variable (ν : CriticalState) (p : NormalizationProbe) {a : ℕ → ℝ} {μ : FieldLaw}
    (ha : IsMesh a) (hw : WeightedCorrelationGrowth ν p a) (hm : ProbeMomentsConverge ν p a μ)
    (i j : Fin 3)
local notation "D" => datum_of_tangent ν p ha hw hm (coordinateFieldMirror i)

/-- Physical (A48) on each signed rectangle. The real margin, endpoint norm,
spectral threshold and spacing prefactor are fixed before choosing the height
or the real center of the rectangle. -/
theorem exists_physicalAngular_height {M : MomentDistribution}
    (hM : RepresentsFieldMoments μ M) (hK : HasMeasurableSeparatedDensity M (separatedMollifiedDensity μ))
    (hc : ∀ n, ContinuousOn (separatedMollifiedDensity μ n) {x | Function.Injective x})
    (hest : PointInsertionCutoffEstimate hM hK hc)
    {k : ℕ} (x : Config 2 (2*k+2)) (hx : Function.Injective x) (hij : i ≠ j)
    {r γ w t₀ : ℝ} (hw' : w < r) (hγ : 0 < γ) (ht₀ : 0 < t₀) (ht₀γ : t₀ ≤ γ/2)
    (hmargin : AngularPhysicalMargin (angularOrderedSplit i x) i j r γ)
    (L : AngularClusterOrbit D i j hij (angularOrderedSplit i x).left r)
    (R : AngularClusterOrbit D i j hij (angularOrderedSplit i x).right r)
    {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (angularVerticalStrip 0 r))
    (htrace : ∀ α : ℝ, |α| ≤ w →
      F α = (mollifiedDensity μ (2*k+2) (planeConfigRotation i j hij α x) : ℂ)) :
    ∃ (C q M₀ : ℝ), 0 < C ∧ 0 < q ∧ 1 ≤ M₀ ∧
      ∀ {u s d b freq : ℝ}, |u| + d ≤ w → |s| = 1 → 0 < d →
        0 < freq → freq*d = Real.pi/2 → 0 < b → ∃ B : ℝ, 1 ≤ B ∧
        B ≤ C * (1 + (t₀ * Real.exp (-(b+1)))⁻¹^3) ∧
        ‖F ((u : ℂ) + ((s*b : ℝ) : ℂ) * I)‖ ≤
          (6*M₀^2*(angularCutoffRatio q (Real.log 2/2) * B)) *
            (1 + 20*(1 + (freq*b - Real.log (1-Real.exp (-(2*freq)))))) := by
  let S := angularOrderedSplit i x
  obtain ⟨C,q,M₀,hC,hq,hM₀,hwindow⟩ := exists_angularPhysical_operatorWindow ν p ha hw hm
    i j hest S hij hw' hγ ht₀ ht₀γ hmargin L R
  refine ⟨C,q,M₀,hC,hq,hM₀,?_⟩
  intro u s d b freq hwidth hs hd hfreq hfd hb
  obtain ⟨B,hB,hBt,A,hwin⟩ := hwindow b hb.le
  have hBpos := zero_lt_one.trans_le hB
  let t := angularHeightDelay t₀ b
  let c := Real.log 2/2
  let ρ := angularCutoffRadius q c B
  have hρ (n : ℕ) : 0 ≤ ρ n := (Real.sqrt_nonneg B).trans (angularCutoffRadius_ge_sqrt _ _ hBpos.le n)
  have hcpos : 0 < c := half_pos (Real.log_pos (by norm_num))
  have hρlim : Tendsto ρ atTop atTop := by
    apply Tendsto.atTop_mul_const _ (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))
    exact Real.sqrt_pos.mpr (mul_pos (zero_lt_one.trans_le (angularCutoffRatio_one_le _ _)) hBpos)
  have htγ : t ≤ γ := (angularHeightDelay_le ht₀.le (by linarith : 0 ≤ b+1)).trans
    (ht₀γ.trans (half_le_self hγ.le))
  have hreal (α : ℝ) (hα : |α| ≤ w) := by
    have har := hα.trans_lt hw'
    obtain ⟨hlinks,hl,hr,_⟩ := hmargin α (abs_le.mp har.le)
    exact (htrace α hα).symm ▸ tendsto_angularOrderedInsertion_real_sorted ν p ha hw hm i j
      hM hK hc (angularHeightDelay_pos ht₀ b) A x hx hij L R α har har hγ htγ hlinks hl hr ρ hρ hρlim
  have hnorm := (hwin.signedCutoffLimit hd hfreq hfd hb hcpos hBpos hM₀ hs hwidth hw' hF hreal).2.2
  exact ⟨B,hB,hBt,by simpa only [Complex.ofReal_mul, mul_assoc] using hnorm⟩

end ConstructiveQFT.Model.Ising3D.ScalingLimit.InsertionOS
end
