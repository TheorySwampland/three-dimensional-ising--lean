module

public import UniqueCFT.Entropy.Planar.Dual.Multiplier

/-! A compressed operator that commutes with all exterior observations
acts by multiplication on the corrected exterior subspace. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar

open MeasureTheory Filter Set

variable {α : Type*} {m n : MeasurableSpace α} [m₀ : MeasurableSpace α]
    {μ : Measure α} [Fact (m ≤ m₀)] [IsFiniteMeasure μ] {q : α → ℝ}

theorem eq_on_record_of_commutes (hn : n ≤ m)
    {T S : Op (Space m μ)} (ht : ∀ D ∈ readings m n μ, Commute D T)
    (hs : ∀ D ∈ readings m n μ, Commute D S)
    (he : T (vacuum m μ) = S (vacuum m μ))
    {x : Space m μ} (hx : AEStronglyMeasurable[n] x.val μ) : T x = S x := by
  have hj : JointEvents μ n n n := fun s h => ⟨s, (le_sup_left : n ≤ n ⊔ n) _ h, Eventually.of_forall fun _ => Iff.rfl⟩
  apply sub_eq_zero.mp
  change (T - S) x = 0
  apply hj.operator_zero hn le_rfl le_rfl _ hx
  intro s t hu hv
  let d := RecordBound.indicator_one (μ := μ) (hn _ (hu.inter hv))
  have hd : d.op ∈ readings m n μ :=
    ⟨_, d, (RecordBound.indicator_one (μ := μ) (hu.inter hv)).measurable, rfl⟩
  refine ⟨d.op (vacuum m μ), indicator_vacuum (hn _ (hu.inter hv)), ?_⟩
  change (T * d.op) (vacuum m μ) - (S * d.op) (vacuum m μ) = 0
  rw [← (ht _ hd).eq, ← (hs _ hd).eq]
  exact sub_eq_zero.mpr (congrArg d.op he)

namespace Correction

variable (h : Correction m n μ q)

/-- The value of the compressed operator in reference coordinates. -/
def symbol (T : Op (Space m μ)) : α → ℂ :=
  (h.inverse.op (T (h.root.op (vacuum m μ)))).val

theorem recognize {T : Op (Space m μ)}
    (hl : h.op * T = T) (hr : T * h.op = T)
    (ht : ∀ D ∈ readings m n μ, Commute D T) :
    ∃ (hg : AEStronglyMeasurable[n] (h.symbol T) μ)
      (hb : ∃ K : ℝ, ∀ᵐ ω ∂μ, ‖h.symbol T ω‖ ≤ K),
      T = mul m μ (h.symbol T) (hg.mono h.sub) hb * h.op := by
  let Y := h.inverse.op * T * h.root.op
  have hy : ∀ D ∈ readings m n μ, Commute D Y := by
    intro D hD
    have hc := ht D hD
    obtain ⟨_, d, _, rfl⟩ := hD
    exact ((d.op_commute h.inverse).mul_right hc).mul_right (d.op_commute h.root)
  have hg : AEStronglyMeasurable[n] (h.symbol T) μ :=
    (h.fixed_iff _).mp (DFunLike.congr_fun hl (h.root.op (vacuum m μ)))
  have hb : ∃ K : ℝ, ∀ᵐ ω ∂μ, ‖h.symbol T ω‖ ≤ K :=
    ⟨_, vacuum_bound_of_commutes h.sub hy hg⟩
  let M := mul m μ (h.symbol T) (hg.mono h.sub) hb
  have he : Y (vacuum m μ) = M (vacuum m μ) := by
    apply eq_of_ae
    filter_upwards [mul_ae m μ (h.symbol T) (hg.mono h.sub) hb (vacuum m μ),
      vacuum_ae m μ] with ω hω h₀
    change h.symbol T ω = _
    exact (hω.trans (by rw [h₀, mul_one])).symm
  have hR : Commute h.root.op M := mul_commutes_readings (v := m)
    (hg.mono h.sub) hb _ ⟨_, h.root, h.root.measurable, rfl⟩
  refine ⟨hg, hb, ?_⟩
  calc
    T = T * h.op := hr.symm
    _ = M * h.op := by
      apply ContinuousLinearMap.ext
      intro x
      let z := projection μ h.sub (h.root.op x)
      have hz : Y z = M z := eq_on_record_of_commutes h.sub hy
        (mul_commutes_readings (hg.mono h.sub) hb) he (projection_adapted μ h.sub _)
      change T (h.root.op z) = (M * h.root.op) z
      rw [← hR.eq]
      exact (h.root_inverse_apply (T (h.root.op z))).symm.trans (congrArg h.root.op hz)

theorem measurable_of_commutes {g : α → ℂ} {hg : AEStronglyMeasurable[m] g μ}
    {hb : ∃ K : ℝ, ∀ᵐ ω ∂μ, ‖g ω‖ ≤ K} (hc : Commute h.op (mul m μ g hg hb)) :
    AEStronglyMeasurable[n] g μ := by
  let M := mul m μ g hg hb
  let Ω := vacuum m μ
  have hu : AEStronglyMeasurable[n] Ω.val μ :=
    aestronglyMeasurable_const.congr (vacuum_ae m μ).symm
  have hR : Commute h.root.op M :=
    mul_commutes_readings (v := m) hg hb _ ⟨_, h.root, h.root.measurable, rfl⟩
  have hx : h.op (M (h.root.op Ω)) = M (h.root.op Ω) :=
    (DFunLike.congr_fun hc.eq _).trans (congrArg M (h.fixes hu))
  have hx' : M (h.root.op Ω) = h.root.op (M Ω) := DFunLike.congr_fun hR.eq.symm Ω
  rw [hx'] at hx
  have hy := (h.fixed_iff _).mp hx
  rw [h.inverse_root_apply] at hy
  refine hy.congr ?_
  filter_upwards [mul_ae m μ g hg hb Ω, vacuum_ae m μ] with ω hh hu'
  exact hh.trans (by rw [show Ω.val ω = 1 from hu', mul_one])

end Correction
end UniqueCFT.Entropy.Planar
end
