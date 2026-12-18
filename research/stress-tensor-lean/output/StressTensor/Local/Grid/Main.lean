module

public import StressTensor.Local.Grid.Limit
public import UniqueCFT.Observation.MixtureGlobal

/-!
Strong convergence of the finite-grid likelihoods in any common
Euclidean observation space.  Both the spin configurations and the
ambient Euclidean dimension may vary.  A single amplified bound controls
the high tensor orders, and the spatial comparison handles each fixed
order on the original critical lattice.
-/

@[expose] public section
noncomputable section
namespace StressTensor.Local.Grid

open Filter MeasureTheory ProbabilityTheory QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTInfra.WightmanAxiom (WightmanFamily)
open UniqueCFT.Observation UniqueCFT.Observation.Mixture
open scoped Topology RealInnerProductSpace

universe u

variable {ν : CriticalState} {μ : FieldLaw} {z : ℝ → NormalizationFactor}
    {W : WightmanFamily 2} {Δ : ℝ} {m : ℕ → Finset Site}
    {E : ℕ → Type u} [∀ n, NormedAddCommGroup (E n)] [∀ n, InnerProductSpace ℝ (E n)]
    [∀ n, MeasurableSpace (E n)] [∀ n, BorelSpace (E n)] [∀ n, FiniteDimensional ℝ (E n)]
    {s t : ℕ → ℕ}

omit [∀ n, BorelSpace (E n)] in
theorem integral_tendsto {f g : ∀ n, E n → ℝ}
    (h : LimL2Bound atTop (fun n => stdGaussian (E n)) (fun n y => g n y - f n y) 0) :
    Tendsto (fun n => ∫ y, (f n y - g n y)^2 ∂stdGaussian (E n)) atTop (𝓝 0) := by
  rw [tendsto_order]
  constructor
  · intro c hc
    exact Eventually.of_forall fun _ => hc.trans_le (integral_nonneg fun _ => sq_nonneg _)
  intro c hc
  obtain ⟨d,hd,hd'⟩ := exists_between hc
  filter_upwards [h _ (Real.sqrt_pos.mpr hd)] with n hn
  have hi := hn.integral_le
  rw [Real.sq_sqrt hd.le] at hi
  simp_rw [sub_sq_comm (f n _) (g n _)]
  exact hi.trans_lt hd'

variable (h : IsMagneticCFTLimit ν z μ W Δ) (L : ℕ) (hm : Stable m)
    (hs : Tendsto s atTop atTop) (ht : Tendsto t atTop atTop)
    (U : ∀ n, Affine.Space (Box (s n) L) →ₗᵢ[ℝ] E n)
    (V : ∀ n, Affine.Space (Box (t n) L) →ₗᵢ[ℝ] E n)
    (hUV : ∀ n x y, ⟪U n x,V n y⟫ = ⟪siteLift (s n) L x,siteLift (t n) L y⟫)

include h hs ht hUV

include hm in
theorem lim_masked :
    LimL2Bound atTop (fun n => stdGaussian (E n)) (fun n y =>
      density (Affine.prior ν (Box (t n) L))
        (V n ∘ Affine.signal (Box (t n) L) (weight ν (t n) (m (t n)))) y -
      density (Affine.prior ν (Box (s n) L))
        (U n ∘ Affine.signal (Box (s n) L) (weight ν (s n) (m (s n)))) y) 0 := by
  obtain ⟨K,hK,hb⟩ := amplified.{u} ν L 2
  refine limL2Bound_zero (fun n => Affine.prior ν (Box (s n) L))
    (fun n => Affine.prior ν (Box (t n) L))
    (fun n => U n ∘ Affine.signal (Box (s n) L) (weight ν (s n) (m (s n))))
    (fun n => V n ∘ Affine.signal (Box (t n) L) (weight ν (t n) (m (t n))))
    (fun n => stdOrthonormalBasis ℝ (E n))
    (fun _ => Affine.prior_nonneg _ _) (fun _ => Affine.prior_total _ _)
    (fun _ => Affine.prior_nonneg _ _) (fun _ => Affine.prior_total _ _)
    one_lt_two hK.le ?_ ?_
  · filter_upwards [hs.eventually (eventually_gt_atTop 0),ht.eventually (eventually_gt_atTop 0)]
      with n hn hn'
    exact ⟨hb _ hn _ (U n),hb _ hn' _ (V n)⟩
  intro k
  refine (tensor_convergence h L k hm hs ht).congr' ?_
  filter_upwards [hs.eventually (eventually_gt_atTop 0),ht.eventually (eventually_gt_atTop 0)]
    with n hn hn'
  exact (spatial_distance ν hn hn' (U := U n) (V := V n) (hUV n) _ _ _ k).symm

include hm in
theorem tendsto_masked :
    Tendsto (fun n => ∫ y, (density (Affine.prior ν (Box (s n) L))
      (U n ∘ Affine.signal (Box (s n) L) (weight ν (s n) (m (s n)))) y -
      density (Affine.prior ν (Box (t n) L))
      (V n ∘ Affine.signal (Box (t n) L) (weight ν (t n) (m (t n)))) y)^2
      ∂stdGaussian (E n)) atTop (𝓝 0) :=
  integral_tendsto (lim_masked h L hm hs ht U V hUV)

theorem tendsto_full :
    Tendsto (fun n => ∫ y, (density (Affine.prior ν (Box (s n) L))
      (U n ∘ Affine.signal (Box (s n) L) (Affine.strength ν (s n))) y -
      density (Affine.prior ν (Box (t n) L))
      (V n ∘ Affine.signal (Box (t n) L) (Affine.strength ν (t n))) y)^2
      ∂stdGaussian (E n)) atTop (𝓝 0) := by
  simpa only [signal_full] using tendsto_masked h L (stable_box L) hs ht U V hUV

end StressTensor.Local.Grid
