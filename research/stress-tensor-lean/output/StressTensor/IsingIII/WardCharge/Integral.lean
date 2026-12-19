module

public import StressTensor.IsingIII.WardCharge.Cutoff
import StressTensor.Primary.Span
import UniqueCFT.Conformal.Flow
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Data.Matrix.Basis

/-! The charge is a genuine integral for every separated background.
Its dependence on the magnetic positions is continuous as long as the
whole closed strain support stays separated. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology ContDiff

open DilationCharge

variable {k m : ℕ} {K : MixedKernel} {χ : RealTest} {p u : Point 2}
    {x : Config 2 k} {y : Config 2 m}

private theorem expand (K : MixedKernel) (x : Config 2 k) (y : Config 2 m)
    (A : Fin k → Tensor) (u : Point 2) (H : Tensor) :
    Primary.head K x y A u H = ∑ i, ∑ j, H i j *
      Primary.head K x y A u (Matrix.single i j 1) := by
  let L : Tensor →ₗ[ℝ] ℝ :=
    { toFun := Primary.head K x y A u
      map_add' := Primary.head_add K x y A u
      map_smul' := Primary.head_smul K x y A u }
  have he (i j : Fin 3) : Matrix.single i j (H i j) =
      H i j • (Matrix.single i j 1 : Tensor) := by
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  have ht := congrArg L (Matrix.matrix_eq_sum_single H)
  simp only [he, map_sum, map_smul, smul_eq_mul] at ht
  exact ht

private theorem separated_nhds (hs : IsSeparated (Fin.cons u x) y) :
    ∀ᶠ z : Config 2 m × Point 2 in 𝓝 (y, u), IsSeparated (Fin.cons z.2 x) z.1 := by
  have hc : Continuous (fun z : Config 2 m × Point 2 => Fin.append (Fin.cons z.2 x) z.1) :=
    (Fin.continuous_append _ _).comp
      ((continuous_snd.finCons (A := fun _ : Fin (k+1) => Point 2) continuous_const).prodMk
        continuous_fst)
  exact (hc.tendsto (y,u)) ((UniqueCFT.isOpen_distinct_config _).mem_nhds hs)

/-- Separation holds throughout a common neighborhood of all the magnetic
positions, uniformly in the integrated stress coordinate. -/
theorem window_nhds (hc : HasCompactSupport (χ : Point 2 → ℝ))
    (hw : ∀ u ∈ tsupport (strainWindow χ p), IsSeparated (Fin.cons u x) y) :
    ∀ᶠ z in 𝓝 y, ∀ u ∈ tsupport (strainWindow χ p), IsSeparated (Fin.cons u x) z :=
  (strainWindow_test hc p).1.isCompact.eventually_forall_of_forall_eventually
    fun u hu => separated_nhds (hw u hu)

theorem integrand_zero (K : MixedKernel) (x : Config 2 k) (y : Config 2 m) (A : Fin k → Tensor)
    (hu : u ∉ tsupport (strainWindow χ p)) : integrand K x y A χ p u = 0 :=
  (K (k+1) m (Fin.cons u x) y).map_coord_zero 0
    (show strainWindow χ p u = 0 from image_eq_zero_of_notMem_tsupport hu)

private theorem integrand_joint (hK : IsSmoothOffDiagonal K)
    (hc : HasCompactSupport (χ : Point 2 → ℝ)) (p : Point 2)
    (hs : IsSeparated (Fin.cons u x) y) (A : Fin k → Tensor) :
    ContinuousAt (fun z : Config 2 m × Point 2 => integrand K x z.1 A χ p z.2) (y, u) := by
  have hpos : Continuous (fun z : Config 2 m × Point 2 =>
      ((Fin.cons z.2 x : Config 2 (k + 1)), z.1)) :=
    (continuous_snd.finCons (A := fun _ : Fin (k+1) => Point 2) continuous_const).prodMk
      continuous_fst
  have hH (H : Tensor) :
      ContinuousAt (fun z : Config 2 m × Point 2 => Primary.head K x z.1 A z.2 H) (y,u) :=
    ((hK (k+1) m (Fin.cons H A)).continuousOn (Fin.cons u x,y) hs).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hpos.tendsto (y,u), separated_nhds hs⟩)
  change ContinuousAt (fun z : Config 2 m × Point 2 =>
    Primary.head K x z.1 A z.2 (strainWindow χ p z.2)) (y,u)
  simp only [expand K x _ A _ (strainWindow χ p _), ContinuousAt]
  exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
    ((((strainWindow_test hc p).2.2 i j).continuous.comp continuous_snd).tendsto (y,u)).mul
      (hH (Matrix.single i j 1))

private theorem integrand_continuous (hK : IsSmoothOffDiagonal K)
    (hc : HasCompactSupport (χ : Point 2 → ℝ))
    (hw : ∀ u ∈ tsupport (strainWindow χ p), IsSeparated (Fin.cons u x) y)
    (A : Fin k → Tensor) : Continuous (integrand K x y A χ p) := by
  have hsub : tsupport (integrand K x y A χ p) ⊆ tsupport (strainWindow χ p) := by
    refine closure_minimal ?_ (isClosed_tsupport _)
    exact fun _ hu => by_contra fun hn => hu (integrand_zero _ _ _ _ hn)
  exact continuous_of_tsupport fun u hu =>
    (integrand_joint hK hc p (hw u (hsub hu)) A).comp
      (f := fun u => (y,u)) (continuous_const.prodMk continuous_id).continuousAt

theorem integrand_integrable (hK : IsSmoothOffDiagonal K)
    (hc : HasCompactSupport (χ : Point 2 → ℝ))
    (hw : ∀ u ∈ tsupport (strainWindow χ p), IsSeparated (Fin.cons u x) y)
    (A : Fin k → Tensor) : Integrable (integrand K x y A χ p) volume :=
  (integrand_continuous hK hc hw A).integrable_of_hasCompactSupport
    ((strainWindow_test hc p).1.mono' fun _ hu =>
      by_contra fun hn => hu (integrand_zero _ _ _ _ hn))

/-- An integrable bound over one fixed compact window controls all
sufficiently small perturbations of the magnetic positions. -/
theorem charge_continuousAt (hK : IsSmoothOffDiagonal K)
    (hc : HasCompactSupport (χ : Point 2 → ℝ))
    (hw : ∀ u ∈ tsupport (strainWindow χ p), IsSeparated (Fin.cons u x) y)
    (A : Fin k → Tensor) :
    ContinuousAt (fun z => charge K x z A χ p) y := by
  let S := tsupport (strainWindow χ p)
  have hS : IsCompact S := (strainWindow_test hc p).1
  obtain ⟨C,hC⟩ := hS.exists_bound_of_continuousOn (integrand_continuous hK hc hw A).continuousOn
  have hb : ∀ᶠ z in 𝓝 y, ∀ u ∈ S, ‖integrand K x z A χ p u‖ ≤ C + 1 := by
    refine hS.eventually_forall_of_forall_eventually fun u hu => ?_
    exact (integrand_joint hK hc p (hw u hu) A).norm.tendsto.eventually_le_const
      (lt_add_of_le_of_pos (hC u hu) one_pos)
  let B := S.indicator (fun _ => C + 1)
  have hB : Integrable B volume :=
    (integrable_indicator_iff hS.measurableSet).mpr (integrableOn_const hS.measure_lt_top.ne)
  refine continuousAt_of_dominated (F := fun z => integrand K x z A χ p)
    ((window_nhds hc hw).mono fun z hz => (integrand_integrable hK hc hz A).aestronglyMeasurable)
    ?_ hB (Eventually.of_forall fun u => ?_)
  · filter_upwards [hb] with z hz
    refine Eventually.of_forall fun u => ?_
    by_cases hu : u ∈ S
    · rw [show B u = C + 1 from Set.indicator_of_mem hu _]
      exact hz u hu
    rw [integrand_zero _ _ _ _ hu, norm_zero, show B u = 0 from Set.indicator_of_notMem hu _]
  · by_cases hu : u ∈ S
    · exact (integrand_joint hK hc p (hw u hu) A).comp
        (f := fun z => (z,u)) (continuous_id.prodMk continuous_const).continuousAt
    simp only [integrand_zero K x _ A hu, continuousAt_const]

end StressTensor.IsingIII.WardCharge
end
