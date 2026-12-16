module

public import UniqueCFT.Lattice.Report.Null.Shift
public import UniqueCFT.Lattice.Report.ReverseArrayShift
import NonzeroQFT.AtlasUpperCubeGeometry

/-! The full lattice report law is stationary. The proof uses the
actual finite sampled arrays on both translated exhaustions. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open QFTModel.Ising3D MeasureTheory Filter Projection Instrument
open ConstructiveQFT.Model.Ising3D.ScalingLimit (eventually_subset_box)
open scoped Classical Topology

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {s : ℕ} (W : Allowed P s) (a : P.menu.A)
    [TopologicalSpace P.menu.A] [DiscreteTopology P.menu.A]
    {f : (Site → P.menu.A) → ℝ}

section

variable [MeasurableSpace P.menu.A] [MeasurableSingletonClass P.menu.A]

omit [DiscreteTopology P.menu.A] in
private theorem exhaust {O : ℕ → Finset Site}
    (h : ∀ j, ∀ᶠ k in atTop, j ∈ O k) (hf : Continuous f) :
    Tendsto (fun k => ((W.array (O k)).law ν.val).mean
      (fun z => f (Update.fill (O k) a z))) atTop (𝓝 (∫ x, f x ∂table W.copies ν.val)) := by
  obtain ⟨B,hB⟩ := bounded hf
  have hx (x : Site → P.menu.A) :
      Tendsto (fun k => Update.fill (O k) a ((O k).restrict x)) atTop (𝓝 x) := by
    refine tendsto_pi_nhds.mpr fun j => tendsto_const_nhds.congr' ?_
    filter_upwards [h j] with k hk
    simp [Update.fill,hk]
  have hn := tendsto_integral_of_dominated_convergence (μ := table W.copies ν.val)
    (F := fun k x => f (Update.fill (O k) a ((O k).restrict x))) (fun _ => B)
    (fun k => ((measurable_of_finite (fun z => f (Update.fill (O k) a z))).comp
      (Finset.measurable_restrict (O k))).aestronglyMeasurable)
    (integrable_const _) (fun _ => ae_of_all _ fun _ => by rw [Real.norm_eq_abs]; exact hB _)
    (ae_of_all _ fun x => (hf.tendsto x).comp (hx x))
  exact hn.congr fun k => W.average (O k) (fun z => f (Update.fill (O k) a z))

omit [DiscreteTopology P.menu.A] in
include a in
theorem stationary (i : Site) (hf : Continuous f) :
    (∫ x, f (shift i x) ∂table W.copies ν.val) = ∫ x, f x ∂table W.copies ν.val := by
  let O := fun m => (box m).image (· + i)
  have h₁ (j) : ∀ᶠ k in atTop, j ∈ O k := by
    filter_upwards [eventually_subset_box {j-i}] with k hk
    exact Finset.mem_image.mpr ⟨j-i,hk (Finset.mem_singleton_self _),sub_add_cancel _ _⟩
  have h₂ (j) : ∀ᶠ k in atTop, j ∈ box k := by
    filter_upwards [eventually_subset_box {j}] with k hk
    exact hk (Finset.mem_singleton_self _)
  have h₃ (k : ℕ) (j : Site) : j+i ∈ O k ↔ j ∈ box k := by
    simp [O]
  exact tendsto_nhds_unique ((exhaust W a h₁ (hf.comp (shift_continuous i))).congr
    fun k => W.array_mean_shift (h₃ k) a f) (exhaust W a h₂ hf)

end

theorem physical_shift (i : Site) (hf : f ∈ invisible W.conditional a) :
    f ∘ shift i ∈ invisible W.conditional a := by
  let _ : MeasurableSpace P.menu.A := ⊤
  exact (actual W a).shift_invisible hf i (fun _ hg => stationary W a i hg)

end UniqueCFT.Report.Null
end
