module

public import UniqueCFT.Entropy.TubeRate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Straight contact after passage to a limiting theory. The two-cut
identity concerns three finite arms. The remaining conclusions require
neither a regulator nor an absolute entropy for any open region. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep

open Set Filter
open scoped Topology
variable {d : ℝ → ℝ → ℝ} {g u v t : ℝ}

/-- The finite-arm chain rule, inclusion monotonicity and the transferred
short-arm upper bound. No half-infinite region is an input. -/
structure ArmLaw (d : ℝ → ℝ → ℝ) (g : ℝ) : Prop where
  nonneg : ∀ u v, 0 ≤ u → 0 ≤ v → 0 ≤ d u v
  mono : ∀ u, 0 ≤ u → MonotoneOn (d u) (Ici 0)
  chain : ∀ u v w, 0 ≤ u → 0 ≤ v → 0 ≤ w →
    d u (v+w) + d v w = d u v + d (u+v) w
  bound : ∀ u v, 0 ≤ u → 0 ≤ v → d u v ≤ min u v * g

/-- Contact with a half-infinite arm, defined only through finite contacts. -/
def armLimit (d : ℝ → ℝ → ℝ) (u : ℝ) : ℝ := sSup (d u '' Ici 0)

/-- Initial slope of the half-infinite contact. -/
def armSlope (d : ℝ → ℝ → ℝ) : ℝ :=
  sSup ((fun u => armLimit d u / u) '' Ioi 0)

namespace ArmLaw

theorem cap_nonneg (h : ArmLaw d g) : 0 ≤ g := by
  simpa using (h.nonneg 1 1 zero_le_one zero_le_one).trans (h.bound 1 1 zero_le_one zero_le_one)

theorem le_mul (h : ArmLaw d g) (hu : 0 ≤ u) (hv : 0 ≤ v) : d u v ≤ u * g :=
  (h.bound u v hu hv).trans (mul_le_mul_of_nonneg_right (min_le_left _ _) h.cap_nonneg)

theorem bddAbove (h : ArmLaw d g) (hu : 0 ≤ u) : BddAbove (d u '' Ici 0) := by
  refine ⟨u*g,?_⟩
  rintro _ ⟨v,hv,rfl⟩
  exact h.le_mul hu hv

theorem le_limit (h : ArmLaw d g) (hu : 0 ≤ u) (hv : 0 ≤ v) : d u v ≤ armLimit d u :=
  le_csSup (h.bddAbove hu) (mem_image_of_mem _ hv)

theorem limit_nonneg (h : ArmLaw d g) (hu : 0 ≤ u) : 0 ≤ armLimit d u :=
  (h.nonneg u 0 hu le_rfl).trans (h.le_limit hu le_rfl)

theorem limit_le (h : ArmLaw d g) (hu : 0 ≤ u) : armLimit d u ≤ u * g := by
  apply csSup_le (nonempty_Ici.image _)
  rintro _ ⟨v,hv,rfl⟩
  exact h.le_mul hu hv

theorem limit_zero (h : ArmLaw d g) : armLimit d 0 = 0 :=
  le_antisymm (by simpa using h.limit_le (u := 0) le_rfl) (h.limit_nonneg le_rfl)

theorem tendsto_limit (h : ArmLaw d g) (hu : 0 ≤ u) :
    Tendsto (d u) atTop (𝓝 (armLimit d u)) := by
  apply tendsto_order.mpr
  constructor
  · intro x hx
    obtain ⟨_,⟨v,hv,rfl⟩,he⟩ := exists_lt_of_lt_csSup (nonempty_Ici.image (d u)) hx
    filter_upwards [eventually_ge_atTop v] with w hw
    exact he.trans_le (h.mono u hu hv ((show 0 ≤ v from hv).trans hw) hw)
  · intro x hx
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with w hw
    exact (h.le_limit hu hw).trans_lt hx

/-- Compare both cuts of a finite tube before taking the long-arm limit. -/
theorem defect (h : ArmLaw d g) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    d u v = armLimit d u + armLimit d v - armLimit d (u+v) := by
  have ht : Tendsto (fun w : ℝ => v+w) atTop atTop :=
    tendsto_const_nhds.add_atTop tendsto_id
  have h₁ := ((h.tendsto_limit hu).comp ht).add (h.tendsto_limit hv)
  have h₂ := (h.tendsto_limit (add_nonneg hu hv)).const_add (d u v)
  have he := tendsto_nhds_unique_of_eventuallyEq h₁ h₂
    ((eventually_ge_atTop (0 : ℝ)).mono fun _ hw => h.chain u v _ hu hv hw)
  linarith only [he]

theorem symm (h : ArmLaw d g) (hu : 0 ≤ u) (hv : 0 ≤ v) : d u v = d v u := by
  rw [h.defect hu hv, h.defect hv hu, add_comm u, add_comm (armLimit d u)]

theorem limit_mono (h : ArmLaw d g) : MonotoneOn (armLimit d) (Ici 0) := by
  intro u hu v hv huv
  apply le_of_tendsto_of_tendsto (h.tendsto_limit hu) (h.tendsto_limit hv)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [h.symm hu ht, h.symm hv ht]
  exact h.mono _ ht hu hv huv

theorem limit_concave (h : ArmLaw d g) : ConcaveOn ℝ (Ici 0) (armLimit d) := by
  apply concaveOn_of_decreasing_increment (fun _ ht => h.limit_nonneg ht)
  intro x u v hx hu hv
  have he := h.mono u hu hx (add_nonneg hx hv) (le_add_of_nonneg_right hv)
  rw [h.defect hu hx, h.defect hu (add_nonneg hx hv), add_comm u x,
    show u+(x+v) = x+u+v by ring] at he
  linarith only [he]

theorem slope_bound (h : ArmLaw d g) : armSlope d ≤ g := by
  apply csSup_le (nonempty_Ioi.image _)
  rintro _ ⟨u,hu,rfl⟩
  rw [div_le_iff₀ (show 0 < u from hu),mul_comm]
  exact h.limit_le (le_of_lt hu)

theorem ratio_le_slope (h : ArmLaw d g) (hu : 0 < u) :
    armLimit d u / u ≤ armSlope d := by
  refine le_csSup ⟨g,?_⟩ (mem_image_of_mem _ hu)
  rintro _ ⟨v,hv,rfl⟩
  rw [div_le_iff₀ (show 0 < v from hv),mul_comm]
  exact h.limit_le (le_of_lt hv)

theorem slope_nonneg (h : ArmLaw d g) : 0 ≤ armSlope d :=
  (div_nonneg (h.limit_nonneg zero_le_one) zero_le_one).trans (h.ratio_le_slope zero_lt_one)

theorem tendsto_slope (h : ArmLaw d g) :
    Tendsto (fun u => armLimit d u / u) (𝓝[>] 0) (𝓝 (armSlope d)) := by
  apply tendsto_order.mpr
  constructor
  · intro x hx
    obtain ⟨_,⟨v,hv,rfl⟩,he⟩ := exists_lt_of_lt_csSup
      (nonempty_Ioi.image (fun u => armLimit d u / u)) hx
    filter_upwards [Ioc_mem_nhdsGT (show 0 < v from hv)] with u hu
    exact he.trans_le (ratio_antitone h.limit_concave h.limit_zero.ge hu.1 hv hu.2)
  · intro x hx
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact (h.ratio_le_slope hu).trans_lt hx

theorem hasDerivWithinAt_limit (h : ArmLaw d g) :
    HasDerivWithinAt (armLimit d) (armSlope d) (Ici 0) 0 := by
  rw [hasDerivWithinAt_iff_tendsto_slope, Ici_sdiff_left]
  exact h.tendsto_slope.congr fun u => by rw [slope_def_field,h.limit_zero,sub_zero,sub_zero]

theorem small_defect (h : ArmLaw d g) (hu : 0 ≤ u) (hv : 0 ≤ v) (hut : u ≤ t) (hvt : v ≤ t) :
    d u v ≤ min u v * ConcaveArm.modulus (armLimit d) (armSlope d) t := by
  rw [h.defect hu hv]
  exact ConcaveArm.defect_le_min h.limit_concave h.limit_zero h.hasDerivWithinAt_limit hu hv hut hvt

theorem no_linear_tail (h : ArmLaw d g) : Tendsto (fun u => armLimit d u / u) atTop (𝓝 0) := by
  have ht := tendsto_rate h.limit_concave (fun _ hu => h.limit_nonneg hu)
  have hi := tendsto_cost_increment h.limit_concave ht zero_le_one
  rw [one_mul] at hi
  have he : Tendsto (fun v => armLimit d (v+1) - armLimit d v) atTop (𝓝 0) := by
    have hv := (tendsto_const_nhds (x := armLimit d 1)).sub (h.tendsto_limit zero_le_one)
    rw [sub_self] at hv
    refine hv.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with v hv'
    rw [h.defect zero_le_one hv', add_comm v]
    ring
  rw [tendsto_nhds_unique hi he] at ht
  exact ht

end ArmLaw
end UniqueCFT.Entropy.Sweep
end
