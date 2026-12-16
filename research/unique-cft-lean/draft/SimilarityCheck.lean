import QFTModel.Ising3D.QuantumFieldTheory.Definition.SeparatedKernel
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import NonzeroQFT.AngularVolume
open QFTInfra.Foundation QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory MeasureTheory
open scoped ContDiff
#check Measure.integral_comp_inv_smul_of_nonneg
#check Measure.integral_comp_smul_of_nonneg
#check Integrable.comp_smul
#check Real.rpow_mul_natCast
#check Real.rpow_sub
#check Real.rpow_neg
#check Real.rpow_add
#check Module.finrank_pi_fintype
#check Module.finrank_pi
#check Module.finrank_pi_fintype_eq_sum
#check ContDiffOn.comp
#check ContDiff.contDiffOn
#check Equiv.smulRight
#check ContinuousLinearEquiv.smulLeft
#check HasCompactSupport.comp_homeomorph
#check tsupport_comp_eq_preimage
#check MeasurePreserving.add_const
#check measurePreserving_add_right
#check MeasurePreserving.integrable_comp_of_integrable
#check MeasurePreserving.integral_comp'
#check Homeomorph.toMeasurableEquiv
#check Homeomorph.addRight
#check Complex.real_smul
#check smul_inv_smul₀
#check inv_smul_smul₀
#check smul_right_injective
#check SchwartzMap.compCLMOfContinuousLinearEquiv
#check SchwartzMap.compCLMOfContinuousLinearEquiv_apply
#check ConstructiveQFT.Model.Ising3D.ScalingLimit.rotationConfigEquiv
#check ConstructiveQFT.Model.Ising3D.ScalingLimit.measurePreserving_rotationConfigEquiv
#check MeasureTheory.integral_map
#check Continuous.aestronglyMeasurable
#check continuous_finsetProd
#check MeasureTheory.integral_const_mul
#check Real.smul_def
example (n : ℕ) : Module.finrank ℝ (Config 2 n) = n * 3 := by
  simp [Config, Point, Module.finrank_pi_fintype]
example (n : ℕ) : (volume : Measure (Config 2 n)).IsAddHaarMeasure := inferInstance
