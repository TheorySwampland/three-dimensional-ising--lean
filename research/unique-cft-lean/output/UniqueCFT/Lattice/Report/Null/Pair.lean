module

public import UniqueCFT.Lattice.Report.Null.Forward
public import UniqueCFT.Lattice.Report.Null.Reverse
import NonzeroQFT.AtlasUpperCubeGeometry

/-! The reverse operator pairs exactly with the finite forward
observation on the two physical infinite-table laws. The forward
observation uses no inputs outside the active cells. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open QFTModel.Ising3D MeasureTheory Filter
open ConstructiveQFT.Model.Ising3D.ScalingLimit (eventually_subset_box)
open scoped Classical Topology

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {s n : ℕ} {W : Allowed P s} {V : Allowed P (s*n)} {hn : 0 < n}
    {t : ℝ} [MeasurableSpace P.menu.A] [MeasurableSingletonClass P.menu.A]
    [TopologicalSpace P.menu.A] [DiscreteTopology P.menu.A]

theorem reverse_pair (h : W.Follows V hn t) (a : P.menu.A)
    {O : Finset Site} {g : (Site → P.menu.A) → ℝ} (hg : Reads O g) :
    ∃ G : (Site → P.menu.A) → ℝ,
      Reads (((P.menu.rule V.slot).update hn t P.menu.mark).inputs O) G ∧
      ∀ f : (Site → P.menu.A) → ℝ, Continuous f →
        (∫ y, g y * W.reverse hn t V.slot a f y ∂Instrument.table V.copies ν.val) =
          ∫ x, G x * f x ∂Instrument.table W.copies ν.val := by
  have : Nonempty P.menu.A := ⟨a⟩
  let T := (P.menu.rule V.slot).update hn t P.menu.mark
  let J := fun m => T.inputs (box m)
  obtain ⟨u,hu⟩ := hg.factor
  let G := forward T O u
  have hG : Reads (T.inputs O) G := forward_reads T _ _
  refine ⟨G,hG,fun f hf => ?_⟩
  obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  have hb (x) : |f x| ≤ B := by simpa only [Real.norm_eq_abs] using hB x (Set.mem_univ _)
  obtain ⟨C,hC⟩ := hg.boxBound Radial.standard
  obtain ⟨D,hD⟩ := hG.boxBound Radial.standard
  have left := tendsto_integral_of_dominated_convergence (μ := Instrument.table V.copies ν.val)
    (F := fun m y => g y * W.back hn t V.slot a (box m) y f) (fun _ => C * B)
    (fun m => (hg.measurable.mul (W.back_local a hn t V.slot (box m) f).measurable).aestronglyMeasurable)
    (integrable_const _) (fun m => ae_of_all _ fun y => by
      rw [Real.norm_eq_abs,abs_mul]
      exact mul_le_mul (hC.size _) (Law.abs_mean_bound _ fun _ => hb _)
        (abs_nonneg _) hC.nonneg)
    (ae_of_all _ fun y => (reverse_limit h a hf y).const_mul (g y))
  have hx (x : Site → P.menu.A) :
      Tendsto (fun m => Update.fill (J m) a ((J m).restrict x)) atTop (𝓝 x) := by
    refine tendsto_pi_nhds.mpr fun j => tendsto_const_nhds.congr' ?_
    filter_upwards [(P.menu.rule V.slot).eventually_covers hn t P.menu.mark {j}] with m hm
    have hmem : j ∈ J m := hm (Finset.mem_singleton_self j)
    simp [Update.fill,hmem]
  have right := tendsto_integral_of_dominated_convergence (μ := Instrument.table W.copies ν.val)
    (F := fun m x => G x * f (Update.fill (J m) a ((J m).restrict x))) (fun _ => D * B)
    (fun m => (hG.measurable.mul ((measurable_of_finite (fun z => f (Update.fill (J m) a z))).comp
      (Finset.measurable_restrict (J m)))).aestronglyMeasurable)
    (integrable_const _) (fun _ => ae_of_all _ fun x => by
      rw [Real.norm_eq_abs,abs_mul]
      exact mul_le_mul (hD.size _) (hb _) (abs_nonneg _) hD.nonneg)
    (ae_of_all _ fun x => ((hf.tendsto x).comp (hx x)).const_mul (G x))
  apply tendsto_nhds_unique _ right
  refine left.congr' ?_
  filter_upwards [eventually_subset_box O] with m hm
  rw [hu]
  exact finite_pair h a hm u f

end UniqueCFT.Report.Null
end
