module

public import UniqueCFT.Selection.ChartEnergy
public import Mathlib.Analysis.Normed.Operator.Basic

/-! A local power estimate can be proved in a stronger norm and used
in a weaker one. Compactness supplies the neighborhood comparison.
The speed constant absorbs the operator norm of the linear map. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection

open Filter Set
open scoped Topology Classical

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Set E} {J : E →L[ℝ] F} {x : E}
    {D : Set F} {T : F → F} {R : E → E}

theorem eventually_embedded (hJ : Function.Injective J) (hK : IsCompact K)
    {P : E → Prop} (h : ∀ᶠ y in 𝓝 x, P y) :
    ∀ᶠ z in 𝓝 (J x), ∀ y ∈ K, J y = z → P y := by
  obtain ⟨U,hU,ho,hx⟩ := mem_nhds_iff.mp h
  have hh : IsClosed (J '' (K \ U)) := ((hK.diff ho).image J.continuous).isClosed
  have hn : J x ∉ J '' (K \ U) := by
    rintro ⟨y,hy,he⟩
    exact hy.2 (hJ he ▸ hx)
  filter_upwards [hh.isOpen_compl.mem_nhds hn] with z hz y hy he
  apply hU
  exact by_contra fun h' => hz ⟨y,⟨hy,h'⟩,he⟩

theorem EnergyAt.embedded (h : EnergyAt (K ∩ J ⁻¹' D) R x)
    (hJ : Function.Injective J) (hK : IsCompact K) (hd : D ⊆ J '' K)
    (ha : ∀ᶠ y in 𝓝 x, y ∈ K → J y ∈ D → R y ∈ K ∧ J (R y) = T (J y)) :
    EnergyAt D T (J x) := by
  obtain ⟨d,f,B,hf⟩ := h
  let d' : PowerControl := {d with c := ‖J‖ * d.c,speed := mul_nonneg (norm_nonneg _) d.speed}
  let g := fun z => if z ∈ J '' K then f (Function.invFun J z) else 0
  have hg (y : E) (hy : y ∈ K) : g (J y) = f y := by
    simp only [g,ite_eq_left (mem_image_of_mem J hy),Function.leftInverse_invFun hJ y]
  refine ⟨d',g,|B|,?_⟩
  filter_upwards [eventually_embedded hJ hK (hf.and ha)] with z hz
  by_cases hm : z ∈ J '' K
  · obtain ⟨y,hy,rfl⟩ := hm
    obtain ⟨⟨hb,hs⟩,h'⟩ := hz y hy rfl
    rw [hg y hy]
    refine ⟨hb.trans (le_abs_self B),fun hD => ?_⟩
    obtain ⟨hr,he⟩ := h' hy hD
    obtain ⟨v,hv,hv'⟩ := hs ⟨hy,hD⟩
    rw [← he,hg _ hr]
    refine ⟨v,hv,?_⟩
    rw [dist_eq_norm,← map_sub]
    rw [dist_eq_norm] at hv'
    exact (J.le_opNorm _).trans ((mul_le_mul_of_nonneg_left hv' (norm_nonneg _)).trans_eq
      (mul_assoc _ _ _).symm)
  exact ⟨by simp only [g,ite_eq_right hm,abs_zero,abs_nonneg],
    fun hD => (hm (hd hD)).elim⟩

end UniqueCFT.Selection
end
