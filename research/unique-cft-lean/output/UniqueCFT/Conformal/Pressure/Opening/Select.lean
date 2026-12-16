module

public import UniqueCFT.Conformal.Pressure.NotchRegular
public import UniqueCFT.Geometry.Pulse.Short.PairScore
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Tactic.Linarith

/-! Choose one inner box and one outer box. The possible jumps for the
inner and the notched outer box form two countable sets, even though
the perturbation runs in opposite directions. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse

open Geometry.Wedge Geometry.Pulse Geometry.Pulse.Short Set UniqueCFT.Modular.Table

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {N : Net H} {T : Translation H} {F : ℂ → ℝ} {A : Set ℂ} {z : ℂ} {r u : ℝ}

private theorem score_dual (ho : Notch.Outer (planeNet N)) (hT : T.Covariant N.alg)
    (hc : Continuous F) (hr : RightRegular (fun t => planeNet N (scoreSet F t)) r)
    (ha : IsOpen A) (hb : Bornology.IsBounded A) (hn : A.Nonempty)
    (he : (fun y => y + z) ⁻¹' scoreSet F r = A) :
    (planeNet N A).commutant ≤ planeNet N (closure A)ᶜ := by
  have hi : scoreSet F r ⊆ (fun y => y + z) '' closure A := by
    intro y hy
    refine ⟨y-z,subset_closure ?_,sub_add_cancel _ _⟩
    rwa [← he,mem_preimage,sub_add_cancel]
  have hk := (hb.isCompact_closure.image (continuous_id.add continuous_const :
    Continuous (fun y : ℂ => y + z))).isBounded.subset hi
  have hm : (scoreSet F r).Nonempty := by
    obtain ⟨y,hy⟩ := hn
    rw [← he] at hy
    exact ⟨_,hy⟩
  exact plane_dual_translate hT (scoreSet_open hc _) ha he
    (plane_dual_recovery (U := scoreSet F) ho hr hk hm
      (fun _ h => ⟨scoreSet_open hc _,scoreSet_strict hc h⟩))

theorem regular_boxes [TopologicalSpace.SeparableSpace H]
    (ho : Notch.Outer (planeNet N)) (hT : T.Covariant N.alg) (hu : 0 < u) :
    ∃ w ∈ Ioo u (2*u), ∃ W ∈ Ioo (64*u) (128*u),
      (planeNet N (Geometry.Pulse.Short.box w)).commutant ≤
        planeNet N (closure (Geometry.Pulse.Short.box w))ᶜ ∧
      (planeNet N (Geometry.Pulse.Short.box W \ closure (Geometry.Pulse.Short.box w))).commutant ≤
        planeNet N (closure (Geometry.Pulse.Short.box W \ closure (Geometry.Pulse.Short.box w)))ᶜ := by
  have h₀ := countable_jump ((planeNet_monotone N).comp (scoreSet_mono innerScore))
  have h₁ := countable_jump ((planeNet_monotone N).comp (scoreSet_mono (frameScore u)))
  have h₂ := h₀.union (h₁.image (fun x : ℝ => -x))
  obtain ⟨w,he,hw⟩ := (h₂.dense_compl ℝ).exists_mem_open isOpen_Ioo
    (nonempty_Ioo.mpr (show u < 2*u by linarith only [hu]))
  have hv := hu.trans hw.1
  let W := 96*u - 2*w
  have hW : W ∈ Ioo (64*u) (128*u) :=
    ⟨by unfold W; linarith only [hu,hw.2],by unfold W; linarith only [hu,hv]⟩
  have hlt : w < W := by linarith only [hw.2,hW.1,hu]
  have hn : (Geometry.Pulse.Short.box w).Nonempty :=
    ⟨⟨0,w/2⟩,⟨neg_lt_zero.mpr hv,hv⟩,half_pos hv,half_lt_self hv⟩
  refine ⟨w,hw,W,hW,?_,?_⟩
  · exact score_dual ho hT innerScore_continuous
      (of_not_not fun h => he (Or.inl h)) (open_rectangle _ _ _)
      (bounded_rectangle _ _ _) hn (innerScore_shift w)
  · exact score_dual ho hT (frameScore_continuous u)
      (of_not_not fun h => he (Or.inr ⟨-w,h,neg_neg w⟩))
      ((open_rectangle _ _ _).sdiff isClosed_closure)
      ((bounded_rectangle _ _ _).subset sdiff_subset)
      (frame_nonempty hv hlt) (frameScore_shift u hv)

end UniqueCFT.Entropy.Pulse
end
