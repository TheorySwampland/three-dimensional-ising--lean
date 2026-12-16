module

public import UniqueCFT.Analysis.Rigidity.Newton.CoverNear
import Mathlib.Tactic.Linarith

/-! Interior tracks on a closed sector retain a common positive
distance from both ends on a smaller radial box. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Newton

open Set Metric Filter
open scoped Topology Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : E} {b : Track E} {L U : ℝ} {m n : ℕ} {f : (E × ℝ) × ℝ → ℝ}

omit [NormedSpace ℝ E] in
theorem small_rectangle {P : E × ℝ → Prop}
    (h : ∀ᶠ z in 𝓝 (a,(0:ℝ)), 0 ≤ z.2 → P z) :
    ∃ δ > (0:ℝ), ∀ y ∈ ball a δ, ∀ r ∈ Ioc (0:ℝ) δ, P (y,r) := by
  obtain ⟨δ,hd,hu⟩ := Metric.mem_nhds_iff.mp h
  refine ⟨δ/2,half_pos hd,?_⟩
  intro y hy r hr
  apply hu _ hr.1.le
  rw [mem_ball,Prod.dist_eq,max_lt_iff,Real.dist_eq,sub_zero,abs_of_pos hr.1]
  exact ⟨(mem_ball.mp hy).trans (half_lt_self hd),hr.2.trans_lt (half_lt_self hd)⟩

theorem Pattern.margin (p : Pattern f a L U m) :
    ∃ η > (0:ℝ), ∃ δ > (0:ℝ), ∀ y ∈ ball a δ, ∀ r ∈ Ioc (0:ℝ) δ,
      ∀ b ∈ p.B, b (y,r) ∈ Ioo (L+η) (U-η) := by
  have hm : ∀ᶠ η in 𝓝 (0:ℝ), ∀ b ∈ p.B, b (a,0) ∈ Ioo (L+η) (U-η) := by
    apply (eventually_all_finset _).mpr
    intro b hb
    obtain ⟨hl,hu⟩ := p.inside b hb
    filter_upwards [gt_mem_nhds (sub_pos.mpr hl),gt_mem_nhds (sub_pos.mpr hu)] with η he hf
    exact ⟨by linarith only [he],by linarith only [hf]⟩
  obtain ⟨η,he,hη⟩ := ((hm.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Ioi (0:ℝ)))).exists
  refine ⟨η,hη,small_rectangle (a := a) (P := fun z => ∀ b ∈ p.B, b z ∈ Ioo (L+η) (U-η)) ?_⟩
  have hh := (eventually_all_finset p.B).mpr fun b hb =>
    ((p.branch b hb).tendsto.eventually (Ioo_mem_nhds (he b hb).1 (he b hb).2))
  exact eventually_nhdsWithin_iff.mp hh

end UniqueCFT.Rigidity.Newton
end
