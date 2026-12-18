module

public import StressTensor.Kernel.Compact
public import StressTensor.KernelScale.Basic
public import UniqueCFT.Lattice.Transfer.Pairing
import UniqueCFT.Entropy.Kosaki.ProductSigma

/-! Full two-end record densities on a common magnetic sample. Each
record may contain the spins of a three-dimensional region. We use the
sensor estimates on a positive radial gap and the convergence of the two
record projections. -/

@[expose] public section
noncomputable section
namespace StressTensor.Kernel

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT.Entropy UniqueCFT.Entropy.Kosaki UniqueCFT.Entropy.Transfer
open UniqueCFT.Transfer UniqueCFT.Coupling
open KernelScale (space)
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {A B : ℕ → Finset Site} {U V : Set (Point 2)}

abbrev Records (r : Realization ν p a μ) (A : ℕ → Finset Site) (U : Set (Point 2)) :=
  GermLimit (bulkMap μ) (space μ U) (fun n => spinSpace (r.measure n) (A n))

/-- Isometric lift to a pair of independent copies of the same coupling. -/
abbrev pairMap (μ : FieldLaw) :=
  Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) ℝ _ ((limit_law μ).prod (limit_law μ))

/-- Lifted likelihood ratios, without any selection of events at the
two ends. The limiting density is a function of the two magnetic records. -/
theorem strong_density (r : Realization ν p a μ) (g : RadialGap a A B)
    (hA : Records r A U) (hB : Records r B V) :
    ∃ (C : ℝ) (k : Lp ℝ 2 (μ.toMeasure.prod μ.toMeasure))
      (v : Lp ℝ 2 (law μ)) (L : TemperedField × TemperedField → ℝ),
      1 ≤ C ∧ DensityLimit ((Copies.product r.measure).draw ν A B) C (pairMap μ k) ∧
      Tendsto (fun n => (sameSample r.measure A B n).lift
        (density (pair ν.val (A n) (B n)))) atTop (𝓝 v) ∧
      Measurable[(localField U).prod (localField V)] L ∧
      k =ᵐ[μ.toMeasure.prod μ.toMeasure] L ∧
      v =ᵐ[law μ] (fun ω => L (ω.1, ω.1)) := by
  have := field_separable μ
  have hu : (lpMeas ℝ ℝ (localField U) 2 μ.toMeasure).HasOrthogonalProjection :=
    inferInstanceAs (space μ U).HasOrthogonalProjection
  have hv : (lpMeas ℝ ℝ (localField V) 2 μ.toMeasure).HasOrthogonalProjection :=
    inferInstanceAs (space μ V).HasOrthogonalProjection
  obtain ⟨c, ha, hb⟩ := r.sensors g
  have hat := localField_le U
  have hbt := localField_le V
  obtain ⟨C, K, v, hC, hK, hV, _⟩ := full_of_paired_tests r.measure c fun i hi =>
    paired_tests_of_germs (A := A ∘ i) (B := B ∘ i) hat hbt (limit_law μ)
      (fun n => r.measure (i n)) (c.comp hi) (hA.comp hi) (hB.comp hi)
      (fun ε he => (ha ε he).map fun s => s.comp hi)
      (fun ε he => (hb ε he).map fun s => s.comp hi)
  obtain ⟨i, t, hi, ht⟩ := exists_endpoint (A := A) hat (limit_law μ) r.measure hA
  obtain ⟨j, s, hj, hs⟩ := exists_endpoint (A := B ∘ i) hbt (limit_law μ)
    (fun n => r.measure (i n)) (hB.comp hi.tendsto_atTop)
  have hk := (hi.comp hj).tendsto_atTop
  obtain ⟨L, hL, he, he'⟩ := Endpoint.common_version (t.comp hj.tendsto_atTop) s ht hs
    (fun n => r.measure (i (j n))) (g := c.comp hk)
    (fun ε h => (ha ε h).map fun t => t.comp hk)
    (fun ε h => (hb ε h).map fun t => t.comp hk)
    (hV.comp hk) (hK.strong.comp hk)
  have hmap := (limit_law μ).prod (limit_law μ)
  have hm : Measurable L := hL.mono (prod_sigma_mono hat hbt) le_rfl
  have hLp : MemLp L 2 (μ.toMeasure.prod μ.toMeasure) := by
    rw [← hmap.map_eq, memLp_map_measure_iff hm.aestronglyMeasurable hmap.aemeasurable]
    exact (Lp.memLp K).ae_eq he'
  have heq : K = pairMap μ (hLp.toLp L) := by
    apply Lp.ext
    exact he'.trans ((Lp.coeFn_compMeasurePreserving _ hmap).trans
      (hmap.quasiMeasurePreserving.ae_eq_comp hLp.coeFn_toLp)).symm
  exact ⟨C, hLp.toLp L, v, L, hC, heq ▸ hK, hV, hL, hLp.coeFn_toLp, he⟩

/-- Sequential statement of the weak-to-strong passage at two records,
allowing arbitrary uniformly square-integrable input directions. -/
theorem strong_prediction (r : Realization ν p a μ) (g : RadialGap a A B)
    (hA : Records r A U) (hB : Records r B V)
    {u : ℕ → Lp ℝ 2 (law μ)} {x : Lp ℝ 2 μ.toMeasure} {M : ℝ}
    (hw : Weak (bulkMap μ) u x) (hu : ∀ n, ‖u n‖ ≤ M)
    (hl : ∀ n, u n ∈ spinSpace (r.measure n) (A n)) :
    Tendsto (fun n => (spinSpace (r.measure n) (B n)).starProjection (u n)) atTop
      (𝓝 (bulkMap μ ((space μ V).starProjection x))) := by
  obtain ⟨_, k, _, _, _, hK, _⟩ := strong_density r g hA hB
  exact predict (L := pairMap μ) (productVector_comp (limit_law μ) (limit_law μ)) hA hB
    hK.strong (fun n _ hf _ hg => spin_kernel_pair (A := A) (B := B) r.measure n hf hg) hw hu hl

end StressTensor.Kernel
end
