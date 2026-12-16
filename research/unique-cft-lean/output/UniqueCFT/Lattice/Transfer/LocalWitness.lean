module

public import UniqueCFT.Lattice.Transfer.RecordSpace
public import UniqueCFT.Lattice.Transfer.PlaneWitness
public import UniqueCFT.Entropy.Kosaki.GermScale
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Hilbert-space upper estimate for the planar germ
-/

@[expose] public section
noncomputable section

namespace UniqueCFT.Narrow.Germ

open MeasureTheory Filter Bornology Entropy Entropy.Kosaki Mixing Transfer
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {d : ℝ} {a : ℕ → ℝ}
    {μ : FieldLaw} {K : CorrelationKernel} {U : Set ℂ} {S : ℕ → Finset Site}
    {Ω : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {σ : ℕ → Ω → SpinConfiguration}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {J : E →ₗᵢ[ℝ] Lp ℝ 2 P}
    {x z : E}

def RemoteUnit (a : ℕ → ℝ) (σ : ℕ → Ω → SpinConfiguration) (U : Set ℂ)
    (J : E →ₗᵢ[ℝ] Lp ℝ 2 P) (z : E) : Prop :=
  ∃ (D : ℝ) (T : ℕ → Finset Site) (G : ℕ → SpinConfiguration → ℝ) (u : ℕ → Lp ℝ 2 P),
    0 < D ∧ (∀ᶠ n in atTop, ∀ y ∈ T n, ∀ w ∈ U, D ≤ dist (latticePoint (a n) y) (lift w)) ∧
    (∀ n, SpinLocal (T n) (G n)) ∧ (∀ n τ, |G n τ| ≤ 1) ∧
    Tendsto u atTop (𝓝 (J z)) ∧ ∀ n, u n =ᵐ[P] fun ω => G n (σ n ω)

def remote (a : ℕ → ℝ) (σ : ℕ → Ω → SpinConfiguration) (U : Set ℂ)
    (J : E →ₗᵢ[ℝ] Lp ℝ 2 P) : Set E :=
  {x | ∃ (r : ℝ) (z : E), RemoteUnit a σ U J z ∧ x = r • z}

theorem RemoteUnit.bounded (hz : RemoteUnit a σ U J z) : ∀ᵐ ω ∂P, |J z ω| ≤ 1 := by
  obtain ⟨_, _, _, u, _, _, _, hg, hu, he⟩ := hz
  obtain ⟨φ, _, ht⟩ := (tendstoInMeasure_of_tendsto_Lp hu).exists_seq_tendsto_ae
  filter_upwards [ht, ae_all_iff.mpr he] with ω hω h
  exact le_of_tendsto hω.abs (Eventually.of_forall fun n => (congrArg abs (h (φ n))).trans_le
    (hg (φ n) _))

variable [IsProbabilityMeasure P]

theorem TileWindows.local_witness
    (hw : TileWindows ν p a σ P m (Metric.thickening d (lift '' U)))
    (hm : m ≤ mΩ) (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hK : RepresentsSeparatedMoments μ K)
    (hσ : ∀ n, MeasurePreserving (σ n) P ν.val.toMeasure)
    (hU : IsBounded U) (hd : 0 < d)
    (hS : ∀ᶠ n in atTop, ∀ t ∈ S n, t 0 = 0)
    (hU' : ∀ᶠ n in atTop, ∀ t ∈ S n, planePoint (a n) t ∈ U)
    {N : Submodule ℝ E}
    (hr : ∀ W : Ω → ℝ, Measurable[m] W → (∀ ω, |W ω| ≤ 1) →
      ∃ b ∈ N, ‖b‖ ≤ 1 ∧ J b =ᵐ[P] W)
    (hx : ∀ᵐ ω ∂P, |J x ω| ≤ 1) (hz : RemoteUnit a σ U J z) :
    LocalWitness J (fun n => spinSpace (hσ n) (S n)) N 1 x z := by
  obtain ⟨D, T, G, u, hD, hT, lg, hg, hu, he⟩ := hz
  choose F lf hf heq using fun n => spin_projection_bounded (hσ n) (S n) zero_le_one hx
  apply LocalWitness.of_measurable hr
  intro ε hε
  exact ⟨u, fun n ω => G n (σ n ω), fun n ω => F n (σ n ω), hu, he, heq,
    hw.plane_witness hm hμ hK hσ hU hd hD hS hU' hT lf hf lg hg hε⟩

theorem locality_of_windows
    (hμ : IsSubsequentialScalingLimit ν p a μ) (hK : RepresentsSeparatedMoments μ K)
    (hσ : ∀ n, MeasurePreserving (σ n) P ν.val.toMeasure)
    (hU : IsBounded U) (hS : ∀ᶠ n in atTop, ∀ t ∈ S n, t 0 = 0)
    (hU' : ∀ᶠ n in atTop, ∀ t ∈ S n, planePoint (a n) t ∈ U)
    {N : ℕ → Submodule ℝ E} [∀ k, (N k).HasOrthogonalProjection] {B : Submodule ℝ E}
    (hN : (⨅ k, N k) ≤ B)
    (hw : ∀ k, ∃ (d : ℝ) (m : MeasurableSpace Ω), 0 < d ∧ m ≤ mΩ ∧
      TileWindows ν p a σ P m (Metric.thickening d (lift '' U)) ∧
      ∀ W : Ω → ℝ, Measurable[m] W → (∀ ω, |W ω| ≤ 1) →
        ∃ b ∈ N k, ‖b‖ ≤ 1 ∧ J b =ᵐ[P] W)
    (hd : Dense (remote a σ U J)) :
    GermLocality J B (fun n => spinSpace (hσ n) (S n)) (remote a σ U J) := by
  refine germ_locality_of_witnesses hN hd ?_
  rintro _ ⟨r, x, hx, rfl⟩ k
  obtain ⟨d, m, hpos, hm, ht, hr⟩ := hw k
  let _ := mΩ
  refine ⟨|r| * 1, mul_nonneg (abs_nonneg _) zero_le_one, ?_⟩
  rintro _ ⟨s, z, hz, rfl⟩
  exact ((ht.local_witness hm hμ hK hσ hU hpos hS hU' hr hx.bounded hz).smul_input r).smul_test s

end UniqueCFT.Narrow.Germ
end
