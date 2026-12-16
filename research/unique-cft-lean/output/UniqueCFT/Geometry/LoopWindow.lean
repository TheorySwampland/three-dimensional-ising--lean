module

public import Mathlib.Order.Filter.Curry
public import Mathlib.Topology.Order.LeftRightNhds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Dyadic deletion of a shrinking polar window. The threshold for the
mesh may depend on each fixed shell. The late-mesh limit is the inner
filter in the resulting estimate. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry

open Filter Set Real
open scoped Topology

variable {ι κ : Type*}

/-- A fixed-angle reading F and an observed window average y. The
increment estimate is at a single fixed angular scale b, with no
uniformity in the mesh threshold as b decreases. -/
structure WindowControl (l : Filter ι) (m : Filter κ) (F : κ → ℝ → ℝ)
    (y : ι × κ → ℝ) (C : ℝ) where
  lo : ι → ℝ
  hi : ι → ℝ
  lo_pos : ∀ᶠ i in l, 0 < lo i
  small : Tendsto hi l (𝓝 0)
  nonneg : 0 ≤ C
  mono : ∀ᶠ k in m, MonotoneOn (F k) (Ioc 0 π)
  shells : ∀ᶠ b in 𝓝[>] (0 : ℝ), ∀ᶠ k in m, F k b - F k (b / 2) ≤ C * b
  measured : ∀ᶠ z in l.curry m, F z.2 (lo z.1) ≤ y z ∧ y z ≤ F z.2 (hi z.1) ∧ lo z.1 ≤ hi z.1

namespace WindowControl

variable {l : Filter ι} {m : Filter κ} {F G : κ → ℝ → ℝ} {y z : ι × κ → ℝ} {C D : ℝ}

/-- Sum finitely many shells before taking the inner limit. -/
theorem dyadic (h : WindowControl l m F y C) :
    ∀ᶠ b in 𝓝[>] (0 : ℝ), ∀ n : ℕ,
      ∀ᶠ k in m, F k b - F k (b * (1/2) ^ n) ≤ 2 * C * b := by
  obtain ⟨d, hd, hs⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp h.shells
  refine mem_nhdsGT_iff_exists_Ioc_subset.mpr ⟨d, hd, ?_⟩
  intro b hb n
  induction n generalizing b with
  | zero =>
      simp only [pow_zero, mul_one, sub_self]
      exact Eventually.of_forall fun _ => mul_nonneg (mul_nonneg two_pos.le h.nonneg) hb.1.le
  | succ n ih =>
      have hh : b / 2 ∈ Ioc 0 d := ⟨half_pos hb.1, (half_le_self hb.1.le).trans hb.2⟩
      have ht : ∀ᶠ k in m, F k b - F k (b / 2) ≤ C * b := hs hb
      filter_upwards [ht, ih hh] with k hk h'
      rw [pow_succ, show b * ((1/2 : ℝ) ^ n * (1/2)) = b / 2 * (1/2) ^ n by ring]
      linarith only [hk, h']

/-- A fixed interior angle controls the entire fine-angle average,
with a cost bounded by twice the first shell estimate. -/
theorem delete (h : WindowControl l m F y C) :
    ∀ᶠ b in 𝓝[>] (0 : ℝ), ∀ᶠ ij in l.curry m, |y ij - F ij.2 b| ≤ 2 * C * b := by
  filter_upwards [h.dyadic, self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds pi_pos)] with b hd (hb : 0 < b) (hp : b < π)
  apply eventually_curry_iff.mpr
  filter_upwards [h.lo_pos, h.small.eventually (gt_mem_nhds hb),
    eventually_curry_iff.mp h.measured] with i hi (hu : h.hi i < b) hμ
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hi hb) (by norm_num : (1/2 : ℝ) < 1)
  have hn' : b * (1/2) ^ n < h.lo i := (lt_div_iff₀' hb).mp hn
  filter_upwards [h.mono, hd n, hμ] with k hm hk hy
  obtain ⟨left, right, le⟩ := hy
  have hw := le.trans hu.le
  have ht := hm ⟨mul_pos hb (pow_pos (by norm_num) n), hn'.le.trans (hw.trans hp.le)⟩
    ⟨hi, hw.trans hp.le⟩ hn'.le
  have hv := hm ⟨hi.trans_le le, hu.le.trans hp.le⟩ ⟨hb, hp.le⟩ hu.le
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (right.trans hv))]
  exact (sub_le_sub_left (ht.trans left) _).trans hk

/-- Equality in the limit for fixed interior angles suffices for the
two shrinking windows. Only differences of the columns need converge. -/
theorem difference (h : WindowControl l m F y C) (h' : WindowControl l m G z D)
    (he : ∀ᶠ b in 𝓝[>] (0 : ℝ), Tendsto (fun k => F k b - G k b) m (𝓝 0)) :
    Tendsto (fun ij => y ij - z ij) (l.curry m) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have h₀ : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  have hs := (h₀.const_mul (2 * C)).add (h₀.const_mul (2 * D))
  simp only [id_eq, mul_zero, add_zero] at hs
  obtain ⟨b, h₁, h₂, h₃, h₄⟩ :=
    (h.delete.and (h'.delete.and (he.and (hs.eventually (gt_mem_nhds (half_pos hε)))))).exists
  have ht := (Metric.tendsto_nhds.mp h₃) (ε / 2) (half_pos hε)
  have hm : Tendsto (Prod.snd : ι × κ → κ) (l.curry m) m := tendsto_snd.mono_left curry_le_prod
  filter_upwards [h₁, h₂, hm.eventually ht] with ij hu hv hw
  rw [Real.dist_eq, sub_zero] at hw ⊢
  have hbound := (abs_sub_le (y ij) (F ij.2 b) (z ij)).trans
    (add_le_add hu ((abs_sub_le _ (G ij.2 b) _).trans
      (add_le_add hw.le (by rw [abs_sub_comm]))))
  change 2 * C * b + 2 * D * b < ε / 2 at h₄
  linarith only [hbound, hv, h₄]

end WindowControl
end UniqueCFT.Geometry
end
