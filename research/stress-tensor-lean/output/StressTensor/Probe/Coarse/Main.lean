module

public import StressTensor.Probe.Coarse.Fixed
public import StressTensor.Affine.Limit
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! The moving power width is Cauchy because every sufficiently small
fixed ratio gives a convergent approximation. Its limit then controls all
the fixed-ratio limits, with no rate needed in the lattice variable. -/

@[expose] public section
noncomputable section
namespace StressTensor.Probe.Coarse

open Filter StressTensor.Affine
open scoped Topology

variable {X : ℝ → ℕ → ℝ → ℝ} {ω l δ τ η κ : ℝ} {F : ℝ → ℝ}

def main (X : ℝ → ℕ → ℝ → ℝ) (l ω R : ℝ) : ℝ :=
  X R (side l R) (Affine.cutoff l ω R)

theorem Fixed.approximation (hf : Fixed X ω F) (h : Unit.Regime l ω δ τ)
    (hx : WindowComparison X η κ) (hη : 0 < η) (hκ : 0 < κ)
    (ht : τ ≤ (1-l)*κ - 4*l) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ a : ℝ in 𝓝[>] 0, ∃ E : ℝ → ℝ,
      Tendsto E atTop (𝓝 (C * a ^ η)) ∧
      ∀ᶠ R : ℝ in atTop, dist (main X l ω R) (F a) ≤ E R := by
  obtain ⟨C,D,c,hC,_,hc,he⟩ := window_to_coarse h hx hη hκ ht
  have hu : ∀ᶠ a : ℝ in 𝓝[>] 0, a < c :=
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hc)
  refine ⟨C,hC,?_⟩
  filter_upwards [self_mem_nhdsWithin, hu, hf] with a ha hu' hf'
  have hp : 0 < a := ha
  obtain ⟨t,M,ho,hr,hM,hfit,ht'⟩ := hf'
  refine ⟨fun R => C * ((t R : ℝ) / R)^η + D * R^(-τ) + dist (X R (t R) M) (F a), ?_, ?_⟩
  · have h1 := (hr.rpow_const (Or.inr hη.le)).const_mul C
    have h2 := (tendsto_rpow_neg_atTop h.power).const_mul D
    have h3 := tendsto_iff_dist_tendsto_zero.mp ht'
    simpa only [mul_zero, add_zero] using (h1.add h2).add h3
  filter_upwards [he (a/2) (half_pos hp), ho, fixed_bounds hp hu' hr hM hfit]
    with R hR hod hb
  have hi := hR (t R) M hod hb.1 hb.2.1 hb.2.2.1 hb.2.2.2
  refine (dist_triangle _ (X R (t R) M) _).trans (add_le_add_left ?_ _)
  rw [dist_comm,Real.dist_eq]
  exact hi

theorem Fixed.limits (hf : Fixed X ω F) (h : Unit.Regime l ω δ τ)
    (hx : WindowComparison X η κ) (hη : 0 < η) (hκ : 0 < κ)
    (ht : τ ≤ (1-l)*κ - 4*l) :
    ∃ L C : ℝ, 0 ≤ C ∧ Tendsto (main X l ω) atTop (𝓝 L) ∧
      Tendsto F (𝓝[>] 0) (𝓝 L) ∧ (∀ᶠ a in 𝓝[>] (0 : ℝ), |F a - L| ≤ C * a ^ η) ∧
      CoarseLimit X ω L := by
  obtain ⟨C,hC,he⟩ := hf.approximation h hx hη hκ ht
  have hz : Tendsto (fun a => C * a^η) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have ha : Tendsto (fun a : ℝ => a) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa only [Real.zero_rpow hη.ne', mul_zero] using
      (ha.rpow_const (Or.inr hη.le)).const_mul C
  have hc : Cauchy (Filter.map (main X l ω) atTop) := by
    refine Metric.cauchy_iff.mpr ⟨inferInstance, fun ε hε => ?_⟩
    obtain ⟨a,ha,E,hE,hu⟩ := ((hz.eventually_lt_const (half_pos hε)).and he).exists
    have hb : ∀ᶠ R in atTop, dist (main X l ω R) (F a) < ε/2 := by
      filter_upwards [hu, hE.eventually_lt_const ha] with R hR hR'
      exact hR.trans_lt hR'
    refine ⟨Metric.ball (F a) (ε/2),hb,?_⟩
    intro x hx' y hy'
    exact (dist_triangle_right x y (F a)).trans_lt
      ((add_lt_add (Metric.mem_ball.mp hx') (Metric.mem_ball.mp hy')).trans_eq (add_halves ε))
  obtain ⟨L,hL⟩ := cauchy_map_iff_exists_tendsto.mp hc
  have hb : ∀ᶠ a in 𝓝[>] (0 : ℝ), |F a - L| ≤ C * a ^ η := by
    filter_upwards [he] with a ha
    obtain ⟨E,hE,hu⟩ := ha
    rw [← Real.dist_eq,dist_comm]
    exact le_of_tendsto_of_tendsto (hL.dist tendsto_const_nhds) hE hu
  have hfl : Tendsto F (𝓝[>] 0) (𝓝 L) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    exact squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
      (hb.mono fun a ha => (Real.dist_eq (F a) L).trans_le ha) hz
  exact ⟨L,C,hC,hL,hfl,hb,hf.coarse hfl⟩

theorem regime (hω : 0 < ω) (hu : ω < 1) (hκ : 0 < κ) :
    ∃ l δ τ : ℝ, Unit.Regime l ω δ τ ∧ τ ≤ (1-l)*κ - 4*l := by
  let δ := (3 * ω + 1) / (1 - ω)
  let l := κ / (2 * (4 + κ))
  have hw := sub_pos.mpr hu
  have hd : 0 < δ := by unfold δ; positivity
  have hd' : 0 < δ - ω * (3 + δ) := by
    have he : δ * (1 - ω) = 3 * ω + 1 := div_mul_cancel₀ _ hw.ne'
    linarith only [he]
  have hl : 0 < l := by unfold l; positivity
  have hl' : l < 1 := (div_lt_one (by positivity : (0:ℝ)<2*(4+κ))).mpr (by linarith)
  have hgap : 0 < (1-l)*κ - 4*l := by
    have he : l * (2 * (4 + κ)) = κ := div_mul_cancel₀ _ (by positivity)
    linarith only [he,hκ]
  obtain ⟨τ,hτ,ht⟩ := exists_between (lt_min (mul_pos hl hd') hgap)
  have hreg : Unit.Regime l ω δ τ :=
    ⟨hl,hl',hω,hu,hd,hd',hτ,(lt_min_iff.mp ht).1⟩
  exact ⟨l,δ,τ,hreg,(lt_min_iff.mp ht).2.le⟩

/-- The auxiliary power width can be chosen inside this argument. This
avoids restricting the given cutoff exponent beyond the interval (0,1). -/
theorem Fixed.exists_limit (hf : Fixed X ω F) (hω : 0 < ω) (hu : ω < 1)
    (hx : WindowComparison X η κ) (hη : 0 < η) (hκ : 0 < κ) :
    ∃ L : ℝ, Tendsto F (𝓝[>] 0) (𝓝 L) ∧ CoarseLimit X ω L ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ a in 𝓝[>] (0 : ℝ), |F a - L| ≤ C * a ^ η := by
  obtain ⟨_,_,_,hreg,ht⟩ := regime hω hu hκ
  obtain ⟨L,C,hC,_,hL,hb,hco⟩ := hf.limits hreg hx hη hκ ht
  exact ⟨L,hL,hco,C,hC,hb⟩

end StressTensor.Probe.Coarse
end
