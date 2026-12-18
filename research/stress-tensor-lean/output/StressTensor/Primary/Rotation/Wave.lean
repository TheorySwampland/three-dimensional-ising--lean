module

public import StressTensor.Primary.Rotation.Projection
public import StressTensor.Local.Grid.Double.Basic
public import StressTensor.Local.Support.Moving

/-! The score reads only one component of the two independent reports.
Projecting a Fourier mode onto that component leaves a Gaussian factor
of magnitude at most one. -/

@[expose] public section
noncomputable section
namespace StressTensor.Primary.Rotation

open Filter MeasureTheory ProbabilityTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.Local StressTensor.Affine UniqueCFT.Observation UniqueCFT.Observation.Mixture
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ γ r : ℝ} {M : ℕ} {f : RealTest} {A : Tensor}

open Grid.Double (E H U lift Common left right first last reference pure p q)

def inject (D : Finset Site) : Space D →ₗᵢ[ℝ] E D where
  toFun x := WithLp.toLp 2 (x,0)
  map_add' x y := by
    apply WithLp.ofLp_injective 2
    exact Prod.ext rfl (add_zero 0).symm
  map_smul' c x := by
    apply WithLp.ofLp_injective 2
    exact Prod.ext rfl (smul_zero c).symm
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp

theorem read_fst {D : Finset Site} (y : E D) :
    readProjection (inject D) y = y.fst := by
  apply ext_inner_right ℝ
  intro x
  rw [readProjection_inner_left,WithLp.prod_inner_apply]
  change ⟪y.fst,x⟫ + ⟪y.snd,(0:Space D)⟫ = _
  rw [inner_zero_right,add_zero]

def doubleScore (ν : CriticalState) (A : Tensor) (γ : ℝ) (s : ℕ) (D : Finset Site) (y : E D) :=
  response ν A γ s D y.fst

variable {s : ℕ → ℕ} {D : ℕ → Finset Site} (hD : ∀ n, D n ⊆ Grid.Box (s n) M)

def sensor (m n : ℕ) : Space (D n) →ₗᵢ[ℝ] Common hD m n :=
  (right hD m n).comp (inject _)

theorem read_sensor (m n : ℕ) (z : Common hD m n) :
    readProjection (sensor hD m n) z = (last hD m n z).fst :=
  (read_read (inject _) (right hD m n) z).symm.trans (read_fst _)

theorem project_sensor (m n : ℕ) (v : E (D m)) :
    readProjection (sensor hD m n) (left hD m n v) =
      project (U (hD n)) (U (hD m) v.fst) := by
  apply ext_inner_right ℝ
  intro x
  rw [readProjection_inner_left,project_inner]
  change ⟪left hD m n v,right hD m n (inject _ x)⟫ = _
  rw [cross_inner,WithLp.prod_inner_apply]
  change ⟪U (hD m) v.fst,U (hD n) x⟫ + ⟪U (hD m) v.snd,U (hD n) 0⟫ = _
  rw [map_zero,inner_zero_right,add_zero]

theorem wave (ν : CriticalState) (A : Tensor) (γ : ℝ)
    (m n : ℕ) (v : E (D m)) (a : ℝ) :
    (∫ y, (doubleScore ν A γ (s n) (D n) (last hD m n y) *
      p ν (s n) (D n) (last hD m n y)) *
        Real.cos (⟪first hD m n y,v⟫ + a) ∂reference hD m n) =
    Real.exp ((‖readProjection (sensor hD m n) (left hD m n v)‖^2 - ‖left hD m n v‖^2) / 2) *
      mode (densityMeasure (stdGaussian (Space (D n))) (law ν (s n) (D n)))
        (response ν A γ (s n) (D n)) a (project (U (hD n)) (U (hD m) v.fst)) := by
  have he := mode_projected (sensor hD m n) (prior ν (D n)) (signal (D n) (strength ν (s n)))
    (direction (D n) (strength ν (s n)) (velocity A 0) (fun _ => γ))
    (prior_nonneg ν _) (prior_total ν _) (left hD m n v) a
  simp only [read_sensor] at he
  rw [← project_sensor hD m n v,read_sensor]
  refine Eq.trans ?_ he
  apply integral_congr_ae
  refine Eventually.of_forall fun y => ?_
  dsimp only [first]
  rw [readProjection_inner_left]
  rfl

variable {hD}

theorem wave_zero (h : IsMagneticCFTLimit ν z μ R Δ) (hA : Silent Δ A γ)
    (hs : Tendsto s atTop atTop) (hD : ∀ n, D n ⊆ Grid.Box (s n) M)
    (hM : 0 < M) (hr : r ≤ (M:ℝ)) (hd : Support.Fits s D r)
    (m : ℕ) (v : E (D m)) (a : ℝ) :
    Tendsto (fun n => ∫ y, (doubleScore ν A γ (s n) (D n) (last hD m n y) *
      p ν (s n) (D n) (last hD m n y)) *
        Real.cos (⟪first hD m n y,v⟫ + a) ∂reference hD m n) atTop (𝓝 0) := by
  have hv := projected_zero h hA hs hD hM hr hd
    (fun n => project (U (hD n)) (U (hD m) v.fst)) a
    (Support.moving_approx hs hD hr hd (U (hD m) v.fst))
  refine squeeze_zero_norm' (Eventually.of_forall fun n => ?_) (by simpa using hv.norm)
  rw [wave,norm_mul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  apply mul_le_of_le_one_left (norm_nonneg _)
  rw [Real.exp_le_one_iff]
  apply div_nonpos_of_nonpos_of_nonneg _ zero_le_two
  apply sub_nonpos.mpr
  rw [← project_eq]
  exact pow_le_pow_left₀ (norm_nonneg _) (project_norm _ _) _

theorem double_bound (ν : CriticalState) (A : Tensor) (γ : ℝ)
    (hs : Tendsto s atTop atTop) (hD : ∀ n, D n ⊆ Grid.Box (s n) M)
    (hM : 0 < M) :
    ∃ C > 0, ∀ᶠ n in atTop, L2Bound (pure (D n)) (doubleScore ν A γ (s n) (D n)) C := by
  obtain ⟨C,hC,hb⟩ := both ν hM A γ
  refine ⟨C,hC,?_⟩
  filter_upwards [hs.eventually hb] with n hn
  exact ((hn _ (hD n)).1.comp (measurePreserving_readProjection (inject _))).congr
    (.of_forall fun y => by rw [Function.comp_apply,read_fst]; rfl)

end StressTensor.Primary.Rotation
end
