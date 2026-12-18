module

public import StressTensor.Kernel.Transfer
public import UniqueCFT.Lattice.Transfer.DiskPrediction

/-! Identify the projection of a weak shell limit by scalar tests of
the raw microscopic reading. Only compact magnetic cylinders supported
strictly outside the larger cube have to be tested. -/

@[expose] public section
noncomputable section
namespace StressTensor.Kernel

open Filter MeasureTheory Metric QFTInfra.Foundation Submodule
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT.Entropy.Kosaki UniqueCFT.Mixing
open UniqueCFT.Transfer UniqueCFT.Coupling
open UniqueCFT.Entropy.Transfer (boundedSample boundedSample_ae)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)
open KernelScale (space)
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {o : ℕ → Site} {z : Point 2} {b t M : ℝ}
    {u : ℕ → Lp ℝ 2 (law μ)} {x y : Lp ℝ 2 μ.toMeasure}
    {S : ℕ → Finset Site} {F : ℕ → SpinConfiguration → ℝ}
    {V : Set (Point 2)}

theorem cylinder_mem {v : Lp ℝ 2 μ.toMeasure} (hv : v ∈ cylinderSet μ V) :
    v ∈ space μ V := by
  obtain ⟨k, f, G, C, hf, hG, _, he⟩ := hv
  have hm : Measurable[localField V] (cylinderTest f G) := by
    let _ := localField V
    exact hG.measurable.comp (Measurable.of_eval fun i => measurable_eval (hf i).1 (hf i).2)
  exact mem_lpMeas_iff_aestronglyMeasurable.mpr ⟨_, hm.stronglyMeasurable, he⟩

theorem project_eq (hy : y ∈ space μ V)
    (h : ∀ g ∈ cylinderSet μ V, ⟪g, x⟫ = ⟪g, y⟫) :
    (space μ V).starProjection x = y := by
  refine eq_starProjection_of_mem_of_inner_eq_zero hy ?_
  intro w hw
  have hc : IsClosed {g | ⟪x - y, g⟫ = 0} :=
    isClosed_eq (continuous_const.inner continuous_id) continuous_const
  refine closure_minimal (s := cylinderSet μ V) ?_ hc (local_cylinder_dense μ V hw)
  intro g hg
  change ⟪x - y, g⟫ = 0
  rw [real_inner_comm, inner_sub_right, h g hg, sub_self]

/-- Pairing condition in original lattice expectations, prior to any
projection onto a sphere or onto a limiting probability space. -/
def ExteriorTests (ν : CriticalState) (p : NormalizationTest) (a : ℕ → ℝ)
    (F : ℕ → SpinConfiguration → ℝ) (μ : FieldLaw)
    (V : Set (Point 2)) (y : Lp ℝ 2 μ.toMeasure) : Prop :=
  ∀ (k : ℕ) (f : Fin k → RealTest) (G : (Fin k → ℝ) → ℝ) (C : ℝ),
    (∀ i, HasCompactSupport ⇑(f i) ∧ tsupport ⇑(f i) ⊆ V) →
    Continuous G → (∀ v, |G v| ≤ C) →
    Tendsto (fun n => ∫ σ, F n σ * cylinderTest f G
      (normalizedMagnetization ν p (a n) σ) ∂ν.val.toMeasure) atTop
      (𝓝 (∫ ω, y ω * cylinderTest f G ω ∂μ.toMeasure))

theorem ExteriorTests.comp (h : ExteriorTests ν p a F μ V y)
    {s : ℕ → ℕ} (hs : Tendsto s atTop atTop) :
    ExteriorTests ν p (a ∘ s) (F ∘ s) μ V y :=
  fun k f G C hf hc hb => (h k f G C hf hc hb).comp hs

/-- Scalar testing at a positive gap determines the whole exterior
projection, even if the weak limit on the inner shell is not unique. -/
theorem exterior_identification (r : Realization ν p a μ)
    (ho : Tendsto (fun n => latticePoint (a n) (o n)) atTop (𝓝 z))
    (hb : 0 < b) (ht : b < t)
    (hf : ∀ n, SpinLocal (S n) (F n))
    (hF : ∀ n, u n =ᵐ[law μ] fun ω => F n (r.spin n ω))
    (hl : ∀ᶠ n in atTop, S n ⊆ inner a o b n)
    (hu : ∀ n, ‖forecast r o b n (u n)‖ ≤ M)
    (hw : Weak (bulkMap μ) (fun n => forecast r o b n (u n)) x)
    (hy : y ∈ space μ {w | t < dist w z}) (he : ExteriorTests ν p a F μ {w | t < dist w z} y) :
    (space μ {w | t < dist w z}).starProjection x = y := by
  refine project_eq hy ?_
  rintro g ⟨k, f, G, C, hloc, hc, hbound, hg⟩
  choose T ht' lh using fun n => cylinder_support ν p (r.limit.1.1 n) f hloc G
  let B := boundedCylinder f hc hbound
  have ha := hw.moving hu (r.sample_limit B hg)
  have hd : (∫ ω, y ω * cylinderTest f G ω ∂μ.toMeasure) = ⟪g, y⟫ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hg] with ξ h
    rw [Real.inner_apply, h, mul_comm]
  have hlim := he k f G C hloc hc hbound
  rw [hd] at hlim
  refine tendsto_nhds_unique ha (hlim.congr' ?_)
  filter_upwards [hl, Metric.tendsto_nhds.mp ho _ (sub_pos.mpr ht)] with n hn hdist
  have hsep := separates_shell ν (o := o n) (s := ⌊b / a n⌋₊ + 1)
    (A := S n) (B := T n) (fun _ hi => Nat.lt_succ_of_le (mem_inner.mp (hn hi))) (by
      intro i hi
      apply Nat.succ_le_of_lt
      by_contra! h
      have h₁ := (mem_inner_iff r.limit.1 hb.le).mp (mem_inner.mpr h)
      have h₂ : t < dist (latticePoint (a n) i) z := ht' n i hi
      linarith only [h₁, h₂, hdist, dist_triangle (latticePoint (a n) i)
        (latticePoint (a n) (o n)) z])
  have hp := spin_projection_predicts (r.measure n) (surface a o b n) (hf n) (hF n)
  have hloc' := recordPrediction_local ν.val (S n) (surface a o b n) (F n)
  rw [real_inner_comm, inner_of_sample (r.measure n)
    (Reads.measurable hloc') (Reads.measurable (lh n)) hp
      (boundedSample_ae (r.measurable_field n) B),
    recordPrediction_separated ν hsep (hf n) (lh n)]

end StressTensor.Kernel
end
