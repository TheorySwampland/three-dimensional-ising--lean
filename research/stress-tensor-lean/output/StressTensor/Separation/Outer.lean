module

public import StressTensor.Separation.RadialJet

/-! In the exchanged term only the far insertion is differentiated.
With the displacement rescaled by the collision radius, its contribution
to degree n vanishes whenever the derivative order exceeds n. -/

@[expose] public section
noncomputable section
namespace StressTensor.Separation

open Filter UniqueCFT.Radial
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology RealInnerProductSpace

variable {μ : FieldLaw} {Δ : ℝ} (hs : IsScaleCovariant μ Δ) {m n : ℕ}

def readout (x : Space μ) : Space μ →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (innerSL ℝ x)

theorem readout_left (x y : Space μ) : readout x y = (⟪x,y⟫ : ℂ) := rfl

theorem readout_right (x y : Space μ) : readout x y = (⟪y,x⟫ : ℂ) := by
  rw [readout_left, real_inner_comm]

theorem real_radius : Tendsto (fun r : ℝ => (r : ℂ)) (𝓝[>] 0) (𝓝 0) := by
  simpa using (Complex.continuous_ofReal.continuousAt (x := 0)).continuousWithinAt
    (s := Set.Ioi 0) |>.tendsto

theorem outer_decay {Y : ℝ → Space μ} (hy : ContinuousAt Y 0)
    (x : Space μ) (hm : n < m) :
    radialCoefficient n (fun r => readout (S hs (-Real.log r) x) (r^m • Y r)) = 0 := by
  apply radial_zero
  apply negligible_iff.mpr
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have ht := ((negligible_iff.mp (negligible_power
    (show (n : ℝ) < m by exact_mod_cast hm))).norm.mul_const ‖x‖).mul
    (hy.norm.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
  rw [norm_zero, zero_mul, zero_mul] at ht
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht
  filter_upwards with r
  have hb := ((S hs (-Real.log r)).le_of_opNorm_le (S_contract hs _) x)
  rw [one_mul] at hb
  have hi := (norm_inner_le_norm (𝕜 := ℝ) (S hs (-Real.log r) x) (Y r)).trans
    (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
  rw [map_smul, Complex.real_smul, readout_left, norm_div, norm_mul, Complex.norm_real,
    Complex.norm_real, power_nat m, ← Complex.ofReal_pow, norm_div, Complex.norm_real]
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, mul_assoc]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hi (norm_nonneg _)) (norm_nonneg _)

theorem outer_term {Y : ℂ → Space μ} (hy : ContDiffAt ℝ m Y 0) (x : Space μ)
    (hm : n < m) (θ : ℝ) :
    radialCoefficient n (fun r => jet m (fun t : ℝ =>
      (⟪S hs (-Real.log r) x, Y ((r : ℂ) * (1 + t * wave 1 θ))⟫ : ℂ))) = 0 := by
  refine Eq.trans (radial_congr ?_) (outer_decay hs (realJet_line hy θ) x hm)
  filter_upwards [real_radius.eventually (hy.eventually (by simp))] with r hr
  let f := fun t : ℝ => Y ((r : ℂ) + t * wave 1 θ)
  have h : ContDiffAt ℝ m f 0 := scaled_line hr θ
  have hd : ContDiffAt ℝ m (fun t : ℝ => f (t * r)) 0 :=
    ContDiffAt.comp 0 (g := f) (f := fun t : ℝ => t * r)
      (by simpa using h) (contDiffAt_id.mul contDiffAt_const)
  have he (t : ℝ) : (r : ℂ) * (1 + t * wave 1 θ) = (r : ℂ) + ↑(t*r) * wave 1 θ := by
    push_cast
    ring
  simp_rw [he]
  exact (jet_linear hd (readout (S hs (-Real.log r) x))).trans
    (congrArg _ (realJet_scale h r))

end StressTensor.Separation
end
