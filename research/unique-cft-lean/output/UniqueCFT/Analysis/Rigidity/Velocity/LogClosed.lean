module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Tactic.FunProp

/-! The range of a finite family of differentials is closed.
Allowing a compact box of logarithmic errors keeps this property,
including at zero coordinates. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.LogBound

open Set Metric Filter
open scoped Topology

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
    {C : ℝ}

theorem close (L : ι → E →L[ℝ] ℝ) (s : ℝ → ι → ℝ)
    (hC : 0 ≤ C) (hs : ContinuousAt s 0)
    (h : ∀ᶠ t in 𝓝[>] (0:ℝ), (∀ i, s t i ≠ 0) ∧
      ∃ v : E, ∀ i, |L i v / s t i - Real.log (s t i)| ≤ C) :
    ∃ v : E, ∀ i, |L i v - s 0 i * Real.log (s 0 i)| ≤ C*|s 0 i| := by
  let A : E →ₗ[ℝ] (ι → ℝ) := LinearMap.pi fun i => (L i).toLinearMap
  let S := closedBall (0 : ι → ℝ) C
  let : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let g : (ι → ℝ) × S → (ι → ℝ) := fun z i =>
    z.1 i * Real.log (z.1 i) + (z.2.val i) * z.1 i
  have hg : Continuous g := by
    refine continuous_pi fun i => ?_
    exact (Real.continuous_mul_log.comp ((continuous_apply i).comp continuous_fst)).add
      (((continuous_apply i).comp (continuous_subtypeVal.comp continuous_snd)).mul
        ((continuous_apply i).comp continuous_fst))
  let T := g ⁻¹' (LinearMap.range A : Set (ι → ℝ))
  have hT : IsClosed T := (LinearMap.range A).isClosed_of_finiteDimensional.preimage hg
  have ht : ∀ᶠ t in 𝓝[>] (0:ℝ), s t ∈ Prod.fst '' T := by
    filter_upwards [h] with t ht
    obtain ⟨hne,v,hv⟩ := ht
    let u : ι → ℝ := fun i => L i v / s t i - Real.log (s t i)
    have hu : u ∈ S := mem_closedBall_zero_iff.mpr ((pi_norm_le_iff_of_nonneg hC).mpr fun i =>
      (Real.norm_eq_abs _).le.trans (hv i))
    refine ⟨(s t,⟨u,hu⟩),⟨v,?_⟩,rfl⟩
    ext i
    change L i v = s t i * Real.log (s t i) + (L i v / s t i - Real.log (s t i)) * s t i
    rw [sub_mul,div_mul_cancel₀ _ (hne i),mul_comm (Real.log _),add_sub_cancel]
  obtain ⟨⟨t,u⟩,⟨v,hv⟩,he⟩ := (isClosedMap_fst_of_compactSpace T hT).mem_of_tendsto
    (hs.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi _))) ht
  change t = s 0 at he
  subst t
  refine ⟨v,fun i => ?_⟩
  have hh : L i v = s 0 i * Real.log (s 0 i) + u.val i * s 0 i := congrFun hv i
  rw [hh,add_sub_cancel_left,abs_mul]
  have hu := (pi_norm_le_iff_of_nonneg hC).mp (mem_closedBall_zero_iff.mp u.property) i
  exact mul_le_mul_of_nonneg_right ((Real.norm_eq_abs _).symm.le.trans hu) (abs_nonneg _)

end UniqueCFT.Rigidity.Velocity.LogBound
end
