module

public import UniqueCFT.Lattice.Transfer.Kernel
public import UniqueCFT.Entropy.Kosaki.ProductVector

/-!
# Identification of the local kernel by its joint-law pairing

The density against independent magnetic samples integrates local
products to the inner product on the single limiting field.
-/

@[expose] public section
noncomputable section

namespace UniqueCFT.Transfer

open MeasureTheory Filter Entropy Entropy.Transfer Entropy.Kosaki
open Coupling (localGerm law limit_law)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {U V : Set ℂ} {A B : ℕ → Finset Site}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {σ : ℕ → Ω → SpinConfiguration}

theorem spin_kernel_pair (hσ : ∀ n, MeasurePreserving (σ n) P ν.val.toMeasure)
    (n : ℕ) {u v : Lp ℝ 2 P}
    (hu : u ∈ spinSpace (hσ n) (A n)) (hv : v ∈ spinSpace (hσ n) (B n)) :
    ⟪((Copies.product hσ).draw ν A B n).lift (density (pair ν.val (A n) (B n))),
      productVector u v⟫ = ⟪u, v⟫ := by
  obtain ⟨f, hf⟩ := recordSpace_read (measurable_record (hσ n) (A n)) u hu
  obtain ⟨g, hg⟩ := recordSpace_read (measurable_record (hσ n) (B n)) v hv
  let D := (Copies.product hσ).draw ν A B n
  let F := fun x y => f x * g y
  have he : productVector u v = D.lift F := by
    have hx : MeasurePreserving Prod.fst (P.prod P) P := measurePreserving_fst
    have hy : MeasurePreserving Prod.snd (P.prod P) P := measurePreserving_snd
    apply Lp.ext
    filter_upwards [productVector_ae u v, D.lift_ae F, hx.quasiMeasurePreserving.ae hf,
      hy.quasiMeasurePreserving.ae hg] with z hz hz' hx' hy'
    rw [hz, hz']
    exact congrArg₂ (· * ·) hx' hy'
  rw [he, D.inner_density (pair_nonneg ν.val)]
  have hmf := (measurable_of_finite f).comp (reads_pattern (A n)).measurable
  have hmg := (measurable_of_finite g).comp (reads_pattern (B n)).measurable
  exact (integral_test ν.val (A n) (B n) F).symm.trans
    (inner_of_sample (hσ n) hmf hmg hf hg).symm

theorem Realization.kernel_pair (r : Realization ν p a μ)
    (hA : GermLimit (bulkMap μ) (germSpace μ U) (fun n => spinSpace (r.measure n) (A n)))
    (hB : GermLimit (bulkMap μ) (germSpace μ V) (fun n => spinSpace (r.measure n) (B n)))
    {K : Lp ℝ 2 ((law μ).prod (law μ))}
    (hK : Tendsto (fun n => ((Copies.product r.measure).draw ν A B n).lift
      (density (pair ν.val (A n) (B n)))) atTop (𝓝 K))
    {u v : Lp ℝ 2 μ.toMeasure} (hu : u ∈ germSpace μ U) (hv : v ∈ germSpace μ V) :
    ⟪K, productVector (bulkMap μ u) (bulkMap μ v)⟫ = ⟪u, v⟫ := by
  have h₁ := hA.recovery _ hu
  have h₂ := hB.recovery _ hv
  have hright := h₁.inner (𝕜 := ℝ) h₂
  rw [LinearIsometry.inner_map_map] at hright
  refine tendsto_nhds_unique (hK.inner (𝕜 := ℝ) (productVector_tendsto h₁ h₂)) ?_
  exact hright.congr fun n => (spin_kernel_pair (A := A) (B := B) r.measure n
    ((spinSpace (r.measure n) (A n)).starProjection_apply_mem _)
    ((spinSpace (r.measure n) (B n)).starProjection_apply_mem _)).symm

end UniqueCFT.Transfer
end
