module

public import UniqueCFT.Entropy.SweepArm
import UniqueCFT.Analysis.ConcaveArm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite arm costs without a bound on the slope at zero

Right monotonicity and the three-arm identity require only a finite
upper bound for each fixed first arm. This permits a concave limiting
cost whose initial secants are unbounded.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.FiniteArm

open Set Filter Sweep
open scoped Topology

/-- Only fixed positive lengths will be divided out. -/
structure Law (d : ℝ → ℝ → ℝ) : Prop where
  nonneg : ∀ u v, 0 ≤ u → 0 ≤ v → 0 ≤ d u v
  mono : ∀ u, 0 ≤ u → MonotoneOn (d u) (Ici 0)
  chain : ∀ u v w, 0 ≤ u → 0 ≤ v → 0 ≤ w →
    d u (v+w) + d v w = d u v + d (u+v) w
  bounded : ∀ u, 0 ≤ u → BddAbove (d u '' Ici 0)

variable {d : ℝ → ℝ → ℝ} {u v : ℝ}

theorem Law.of_armLaw {g : ℝ} (h : ArmLaw d g) : Law d :=
  ⟨h.nonneg, h.mono, h.chain, fun _ hu => h.bddAbove hu⟩

theorem Law.le_limit (h : Law d) (hu : 0 ≤ u) (hv : 0 ≤ v) : d u v ≤ armLimit d u :=
  le_csSup (h.bounded _ hu) (mem_image_of_mem _ hv)

theorem Law.limit_nonneg (h : Law d) (hu : 0 ≤ u) : 0 ≤ armLimit d u :=
  (h.nonneg u 0 hu le_rfl).trans (h.le_limit hu le_rfl)

theorem Law.tendsto_limit (h : Law d) (hu : 0 ≤ u) :
    Tendsto (d u) atTop (𝓝 (armLimit d u)) := by
  refine tendsto_order.mpr ⟨?_,fun _ hx => ?_⟩
  · intro x hx
    obtain ⟨_,⟨v,hv,rfl⟩,he⟩ := exists_lt_of_lt_csSup (nonempty_Ici.image (d u)) hx
    filter_upwards [eventually_ge_atTop v] with w hw
    exact he.trans_le (h.mono u hu hv ((show 0 ≤ v from hv).trans hw) hw)
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with w hw
    exact (h.le_limit hu hw).trans_lt hx

theorem Law.defect (h : Law d) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    d u v = armLimit d u + armLimit d v - armLimit d (u+v) := by
  have ht : Tendsto (fun w : ℝ => v+w) atTop atTop :=
    tendsto_const_nhds.add_atTop tendsto_id
  have h₁ := ((h.tendsto_limit hu).comp ht).add (h.tendsto_limit hv)
  have h₂ := (h.tendsto_limit (add_nonneg hu hv)).const_add (d u v)
  have he := tendsto_nhds_unique_of_eventuallyEq h₁ h₂
    ((eventually_ge_atTop (0 : ℝ)).mono fun _ hw => h.chain u v _ hu hv hw)
  exact (eq_sub_iff_add_eq).mpr he.symm

theorem Law.limit_concave (h : Law d) : ConcaveOn ℝ (Ici 0) (armLimit d) := by
  apply concaveOn_of_decreasing_increment (fun _ ht => h.limit_nonneg ht)
  intro x u v hx hu hv
  have he := h.mono u hu hx (add_nonneg hx hv) (le_add_of_nonneg_right hv)
  rw [h.defect hu hx, h.defect hu (add_nonneg hx hv), add_comm u x,
    show u+(x+v) = x+u+v by ring] at he
  linarith only [he]

/-- Every secant from zero is finite. No uniform bound on them is used. -/
theorem secant_antitone {F : ℝ → ℝ} (hf : ConcaveOn ℝ (Ici 0) F) (h₀ : 0 ≤ F 0) :
    AntitoneOn (fun t => F t / t) (Ioi 0) := by
  intro x hx y hy hxy
  have h := hf.antitoneOn_slope_gt (show (0 : ℝ) ∈ Ici 0 from le_rfl)
    ⟨(show 0 < x from hx).le, hx⟩ ⟨(show 0 < y from hy).le, hy⟩ hxy
  simp only [slope_def_field, sub_zero] at h
  rw [div_le_div_iff₀ hy hx]
  rw [div_le_div_iff₀ hy hx] at h
  linarith only [h, mul_le_mul_of_nonneg_left hxy h₀]

theorem Law.ratio_antitone (h : Law d) :
    AntitoneOn (fun t => armLimit d t / t) (Ioi 0) :=
  secant_antitone h.limit_concave (h.limit_nonneg le_rfl)

end UniqueCFT.Entropy.FiniteArm
end
