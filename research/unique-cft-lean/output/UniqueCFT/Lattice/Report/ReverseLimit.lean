module

public import UniqueCFT.Lattice.Report.ReverseDecay
import NonzeroQFT.AtlasUpperCubeGeometry
import Mathlib.Tactic.Linarith

/-! A reverse operator on radially regular observables. The all-output
limit is uniform over every assignment of the coarse alphabet. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open QFTModel.Ising3D Filter Radial Response.Block
open ConstructiveQFT.Model.Ising3D.ScalingLimit (mem_box_iff_latticeRadius_le)
open scoped Classical Topology

/-- The unit ball of real readings with a radial exponential modulus. -/
structure BoxUnit {A : Type} (w : Weight) (f : (Site → A) → ℝ) : Prop where
  size : ∀ x, |f x| ≤ 1
  localize : ∀ m : ℕ, ∀ x y, (∀ j ∈ box m, x j = y j) → |f x - f y| ≤ w.value⁻¹ ^ m

variable {A : Type} {w : Weight} {f : (Site → A) → ℝ}

theorem cut_box (a : A) (m : ℕ) (x : Site → A) {j : Site} (hj : j ∈ box m) :
    cut a m x j = x j :=
  cut_eq a x (mem_around.mpr (by rw [sub_zero]; exact mem_box_iff_latticeRadius_le.mp hj))

theorem cut_reads (a : A) (m : ℕ) (f : (Site → A) → ℝ) :
    Reads (box m) (f ∘ cut a m) := by
  intro x y h
  refine congrArg f (congrArg (pin a m) (funext fun i => h _ ?_))
  exact mem_box_iff_latticeRadius_le.mpr (by
    have hi := mem_around.mp i.property
    rwa [sub_zero] at hi)

theorem BoxUnit.truncate (hf : BoxUnit w f) (a : A) (m : ℕ) (x : Site → A) :
    |f x - f (cut a m x)| ≤ w.value⁻¹ ^ m :=
  hf.localize m x _ (fun _ hj => (cut_box a m x hj).symm)

namespace Allowed

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {s n k m l : ℕ} {W : Allowed P s} {V : Allowed P (s*n)} {hn : 0 < n}
    {t : ℝ} {f g : (Site → P.menu.A) → ℝ} {x y : Site → P.menu.A}

/-- Evaluate a real reading of the preceding alphabet conditional on all
outputs of the given actual update. -/
def reverse (W : Allowed P s) (hn : 0 < n) (t : ℝ) (i : P.menu.I) (a : P.menu.A)
    (f : (Site → P.menu.A) → ℝ) (y : Site → P.menu.A) : ℝ :=
  limUnder atTop (fun m => W.back hn t i a (box m) y f)

theorem back_gap (W : Allowed P s) (hn : 0 < n) (t : ℝ) (i : P.menu.I) (a : P.menu.A)
    (O : Finset Site) (y : Site → P.menu.A) {ε : ℝ} (hg : ∀ z, |f z - g z| ≤ ε) :
    |W.back hn t i a O y f - W.back hn t i a O y g| ≤ ε := by
  unfold back
  dsimp only
  rw [← Law.mean_sub]
  exact Law.abs_mean_bound _ (fun _ => hg _)

namespace Follows

variable (h : W.Follows V hn t) (a : P.menu.A) (hf : BoxUnit w f)

include h hf in
theorem middle (hkm : k ≤ m) (howner : ∀ i ∈ box l, owner n i ∈ box k)
    (hxy : ∀ j ∈ box m, x j = y j) {u v : ℕ} (hu : m ≤ u) (hv : m ≤ v) :
    |W.back hn t V.slot a (box u) x f - W.back hn t V.slot a (box v) y f| ≤
      2 * w.value⁻¹ ^ l + Reach.budget (k+1) (box m) (box m) := by
  have h₁ := W.back_gap hn t V.slot a (box u) x (g := f ∘ cut a l) (hf.truncate a l)
  have h₂ := W.back_gap hn t V.slot a (box v) y (g := f ∘ cut a l) (hf.truncate a l)
  have h₃ := h.back_tail a hkm
    (O := box u) (O' := box v)
    (fun _ hi => mem_box_iff_latticeRadius_le.mpr ((mem_box_iff_latticeRadius_le.mp hi).trans hu))
    (fun _ hi => mem_box_iff_latticeRadius_le.mpr ((mem_box_iff_latticeRadius_le.mp hi).trans hv))
    hxy howner (cut_reads a l f) (fun _ => hf.size _)
  exact abs_le.mpr ⟨by linarith only [abs_le.mp h₁, abs_le.mp h₂, abs_le.mp h₃],
    by linarith only [abs_le.mp h₁, abs_le.mp h₂, abs_le.mp h₃]⟩

include h hf in
theorem back_cauchy {ε : ℝ} (he : 0 < ε) :
    ∃ m : ℕ, ∀ u ≥ m, ∀ v ≥ m, ∀ x,
      |W.back hn t V.slot a (box u) x f - W.back hn t V.slot a (box v) x f| ≤ ε/2 := by
  have hp := tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr w.pos.le) w.decay
  obtain ⟨l,hl⟩ := (hp.eventually_le_const (show 0 < ε/8 by positivity)).exists
  have ho (j) (hj : j ∈ box l) : owner n j ∈ box (l+1) :=
    owner_box hn (mem_box_iff_latticeRadius_le.mpr
      ((mem_box_iff_latticeRadius_le.mp hj).trans (Nat.le_mul_of_pos_left _ hn)))
  have ht := (Reach.budget_limit (l+1+1)).eventually_le_const (show 0 < ε/4 by positivity)
  obtain ⟨m,hm,hb⟩ := ((eventually_ge_atTop (l+1)).and ht).exists
  refine ⟨m,fun u hu v hv x => (h.middle a hf hm ho (x := x) (y := x)
    (fun _ _ => rfl) hu hv).trans ?_⟩
  linarith only [hl,hb]

include h hf in
theorem reverse_limit (x : Site → P.menu.A) :
    Tendsto (fun m => W.back hn t V.slot a (box m) x f) atTop
      (𝓝 (W.reverse hn t V.slot a f x)) := by
  apply tendsto_nhds_limUnder
  apply cauchySeq_tendsto_of_complete
  refine Metric.cauchySeq_iff.mpr fun ε he => ?_
  obtain ⟨m,hm⟩ := h.back_cauchy a hf he
  exact ⟨m,fun u hu v hv => (Real.dist_eq _ _).trans_lt
    ((hm u hu v hv x).trans_lt (half_lt_self he))⟩

include h hf in
theorem reverse_uniform :
    TendstoUniformly (fun m x => W.back hn t V.slot a (box m) x f)
      (W.reverse hn t V.slot a f) atTop := by
  apply Metric.tendstoUniformly_iff.mpr
  intro ε he
  obtain ⟨m,hm⟩ := h.back_cauchy a hf he
  filter_upwards [eventually_ge_atTop m] with u hu x
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (le_of_tendsto (((h.reverse_limit a hf x).sub tendsto_const_nhds).abs)
    ((eventually_ge_atTop m).mono fun v hv => hm v hv u hu x)) (half_lt_self he)

end Follows
end Allowed
end UniqueCFT.Report
end
