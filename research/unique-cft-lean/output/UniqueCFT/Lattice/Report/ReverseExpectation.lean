module

public import UniqueCFT.Lattice.Report.ReverseAverage
import NonzeroQFT.AtlasUpperCubeGeometry

/-! The reverse transition on an entire coarse record pushes its
actual law back to the preceding fine law on all radial readings. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open QFTModel.Ising3D MeasureTheory Filter Radial
open ConstructiveQFT.Model.Ising3D.ScalingLimit (eventually_subset_box)
open scoped Classical Topology

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {s n : ℕ} {W : Allowed P s} {V : Allowed P (s*n)} {hn : 0 < n} {t : ℝ}

theorem Formula.eventually_covers {A : Type} [Fintype A] {φ : A → A} {r m : ℝ}
    (F : Formula φ r m) (hn : 0 < n) (t : ℝ) (H : A → ℝ) (S : Finset Site) :
    ∀ᶠ k : ℕ in atTop, S ⊆ (F.update hn t H).inputs (box k) := by
  filter_upwards [eventually_subset_box (S.image (Response.Block.owner n))] with k hk i hi
  exact (F.mem_inputs hn t H i _).mpr (hk (Finset.mem_image_of_mem _ hi))

namespace Allowed.Follows

variable {w : Weight} {f : (Site → P.menu.A) → ℝ} (a : P.menu.A) (h : W.Follows V hn t)
    (hf : BoxUnit w f)

include hf in
theorem fill_limit (hn : 0 < n) (t : ℝ) (i : P.menu.I) (x : Site → P.menu.A) :
    Tendsto (fun m =>
      let J := ((P.menu.rule i).update hn t P.menu.mark).inputs (box m)
      f (Update.fill J a (J.restrict x))) atTop (𝓝 (f x)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨l,hl⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr w.pos.le)
    w.decay).eventually_lt_const hε).exists
  filter_upwards [(P.menu.rule i).eventually_covers hn t P.menu.mark (box l)] with m hm
  rw [Real.dist_eq]
  refine (hf.localize l _ _ ?_).trans_lt hl
  exact fun j hj => by simp [Update.fill,hm hj]

include h hf in
theorem expectation [MeasurableSpace P.menu.A] [MeasurableSingletonClass P.menu.A] :
    (∫ y, W.reverse hn t V.slot a f y ∂Instrument.table V.copies ν.val) =
      ∫ x, f x ∂Instrument.table W.copies ν.val := by
  let J := fun m => ((P.menu.rule V.slot).update hn t P.menu.mark).inputs (box m)
  have : Nonempty P.menu.A := ⟨a⟩
  have h₁ := tendsto_integral_of_dominated_convergence
    (μ := Instrument.table V.copies ν.val) (F := fun m y => W.back hn t V.slot a (box m) y f)
    (fun _ => (1:ℝ))
    (fun m => (W.back_local a hn t V.slot (box m) f).measurable.aestronglyMeasurable)
    (integrable_const _) (fun m => ae_of_all _ fun y => by
      rw [Real.norm_eq_abs]
      exact Law.abs_mean_bound _ fun _ => hf.size _)
    (ae_of_all _ (h.reverse_limit a hf))
  have h₂ := tendsto_integral_of_dominated_convergence
    (μ := Instrument.table W.copies ν.val)
    (F := fun m x => f (Update.fill (J m) a ((J m).restrict x))) (fun _ => (1:ℝ))
    (fun m => ((measurable_of_finite (fun z => f (Update.fill (J m) a z))).comp
      (Finset.measurable_restrict (J m))).aestronglyMeasurable)
    (integrable_const _) (fun _ => ae_of_all _ fun _ => by rw [Real.norm_eq_abs]; exact hf.size _)
    (ae_of_all _ (fill_limit a hf hn t V.slot))
  exact tendsto_nhds_unique (h₁.congr (fun m => h.back_average a (box m) f)) h₂

end Allowed.Follows
end UniqueCFT.Report
end
