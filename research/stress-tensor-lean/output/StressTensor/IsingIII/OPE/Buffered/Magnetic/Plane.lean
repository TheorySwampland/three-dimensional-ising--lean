module

public import StressTensor.IsingIII.OPE.Buffered.Magnetic.Plane.Product
public import StressTensor.IsingIII.OPE.Buffered.Magnetic.Basic
public import StressTensor.IsingIII.RealTime.Gap
import Mathlib.Tactic.Linarith

/-! Strong convergence of shrinking Euclidean words on the time-zero
plane. Only the exterior predictions are multiplied in the L² limit. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.OPE.Buffered.Magnetic

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor (IsMagneticCFTLimit)
open UniqueCFT UniqueCFT.Coupling UniqueCFT.GNS.Spectrum
open UniqueCFT.Radial (Ambient localSpace localSpace_mono)
open UniqueCFT.Entropy.Kosaki (complexVector complexVector_project)
open RealTime.Chain (bundle)
open KernelScale (space)
open scoped Topology

attribute [local instance] Wick.plane_le

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ ρ : ℝ} {p : NormalizationTest} {a : ℕ → ℝ} {n : ℕ}

/-- The raw positive-time word and the product of its predictions
have identical plane projections even at finite test width. -/
theorem record_exchange (hμ : IsSubsequentialScalingLimit ν p a μ) (c : ℝ)
    (u : OrderedTest n) {F Y : Fin n → Ambient μ} {U : Fin n → Set (Point 2)}
    (hu : ∀ i, Wick.negativeTime ⊆ U i)
    (hs : ∀ i j, i ≠ j → tsupport ⇑(u.f j) ⊆ U i)
    (hae : ∀ i, F i =ᵐ[μ.toMeasure] fun ω => c * ω (u.f i))
    (hp : ∀ i, Y i = (space μ (U i)).starProjection (F i))
    (hY : ∀ i, Joint.Capped (μ := μ) (Y i))
    (hl : ∀ i j, i ≠ j → Y j ∈ localSpace μ (U i)) :
    (c : ℂ) ^ n • Wick.record hμ ⟨n,u⟩ =
      (Wick.plane μ).orthogonalProjectionOnto (complexVector (bundle (η := μ) Y)) := by
  have hv : (c : ℂ) ^ n • u.vector hμ = complexVector (scaledProduct hμ c u.f) := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_smul ((c : ℂ) ^ n) (u.vector hμ), u.vector_ae hμ,
      Complex.ofRealCLM.coeFn_compLp (scaledProduct hμ c u.f), scaledProduct_ae hμ c u.f]
      with ω h₁ h₂ h₃ h₄
    simp only [h₁, h₂, OrderedTest.eval, complexVector, h₃, Complex.ofRealCLM_apply,
      h₄, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_pow]
  change (c : ℂ) ^ n • (Wick.plane μ).orthogonalProjectionOnto (u.vector hμ) = _
  rw [← map_smul, hv]
  apply Subtype.ext
  rw [Submodule.coe_orthogonalProjectionOnto_apply, Submodule.coe_orthogonalProjectionOnto_apply]
  unfold Wick.plane
  rw [complexVector_project, complexVector_project]
  apply congrArg complexVector
  apply ext_inner_left ℝ
  intro Z
  rw [← Submodule.inner_starProjection_left_eq_right, ← Submodule.inner_starProjection_left_eq_right]
  have hZ := (lpMeas ℝ ℝ globalGerm 2 μ.toMeasure).starProjection_apply_mem Z
  refine Joint.Probe.test_bounded (U := Wick.negativeTime) ?_ (Wick.plane_below_negative hμ hZ)
  intro T ht hT
  exact exchange_scaledProduct hμ c u.compact hs hae hp hY hl hT
    (fun i => localSpace_mono μ (hu i) ht)

/-- Every narrowing sequence gives the same plane vector. Neither the
profiles of the windows nor their relative rates are fixed. -/
theorem tendsto_record (h : IsMagneticCFTLimit ν z μ R Δ) (p : NormalizationTest)
    (ha : IsVanishingMesh a) {X : Config 2 n} {u : ℕ → OrderedTest n}
    (hu : Narrows X u) (hρ : 0 < ρ) (ht : ∀ i, 3 * ρ < X i 0)
    (hd : ∀ i j, i ≠ j → 4 * ρ < dist (X i) (X j)) :
    Tendsto (fun k => (Joint.probeScale μ p : ℂ) ^ n • Wick.record (RealTime.tangent h p ha)
      ⟨n,u k⟩) atTop (𝓝 ((Wick.plane (Probe.law μ p)).orthogonalProjectionOnto
        (complexVector (bundle (η := Probe.law μ p) (fun i : Fin n => Probe.representative h p (X i) ρ))))) := by
  have hv := Probe.representative_family h p
  have hl := Probe.full h p
  have hs := Probe.scale h p
  choose Y B hY hcap using fun i => (hu i).capped h hl hs hv hρ
  let W (k : ℕ) (i : Fin n) := Y i k
  let V (i : Fin n) := Probe.representative h p (X i) ρ
  have htend := tendsto_bundle (Y := W) (F := V) (μ := Probe.law μ p) hY
    (fun i => ⟨B i, (hcap i).mono fun _ hk => hk.1⟩)
    (fun i => (Probe.representative_shell h p (X i)).bound ρ hρ)
  let P := (Wick.plane (Probe.law μ p)).orthogonalProjectionOnto
  have hc : Continuous (fun v : Ambient (Probe.law μ p) => P (complexVector v)) :=
    P.continuous.comp (Complex.ofRealCLM.compLpL 2 (Probe.law μ p).toMeasure).continuous
  have hpast (i : Fin n) : Wick.negativeTime ⊆ Joint.exterior (X i) ρ := by
    intro q hq
    change ρ < dist q (X i)
    apply lt_of_lt_of_le _ (dist_le_pi_dist q (X i) 0)
    rw [Real.dist_eq]
    linarith only [show q 0 < 0 from hq, hρ, ht i, neg_le_abs (q 0 - X i 0)]
  have hfar (i j : Fin n) (hij : i ≠ j) :
      Metric.ball (X j) (2 * ρ) ⊆ Joint.exterior (X i) ρ := by
    intro q hq
    change ρ < dist q (X i)
    have hdist := dist_triangle (X i) q (X j)
    rw [dist_comm (X i) q] at hdist
    linarith only [hd i j hij, hρ, Metric.mem_ball.mp hq, hdist]
  refine ((hc.tendsto _).comp htend).congr' ?_
  filter_upwards [eventually_all.mpr hcap, eventually_all.mpr (fun i => hu i ρ hρ)]
    with k hk hw
  choose F hF hproj using fun i => (hk i).2.2
  have hsupport (j : Fin n) : tsupport ⇑((u k).f j) ⊆ Metric.ball (X j) (2 * ρ) :=
    (closure_minimal (hw j).support Metric.isClosed_closedBall).trans
      (Metric.closedBall_subset_ball (by linarith only [hρ]))
  exact (record_exchange (RealTime.tangent h p ha) (Joint.probeScale μ p) (u k)
    (Y := W k) (F := F) hpast (fun i j hij => (hsupport j).trans (hfar i j hij))
    hF hproj (fun i => ⟨B i, (hk i).1⟩)
    (fun i j hij => localSpace_mono _ (hfar i j hij) (hk j).2.1)).symm

#check @record_exchange
#print axioms record_exchange

#check @tendsto_record
#print axioms tendsto_record

end StressTensor.IsingIII.OPE.Buffered.Magnetic
end
