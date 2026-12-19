module

public import StressTensor.IsingIII.RadialSpin.Odd.Cutoff.Rescale
public import UniqueCFT.Conformal.Radial.Ball
import UniqueCFT.Field.TwoPointGeometry
import Mathlib.Tactic.Linarith

/-! Subtract a translated cutoff at each magnetic point. The remainder
vanishes on a neighborhood of each small closed ball and outside the
original cutoff. All assertions include the empty configuration. -/

@[expose] public section
namespace StressTensor.IsingIII.RadialSpin.Odd

open Filter QFTInfra.Foundation UniqueCFT.Radial
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology

variable {χ : RealTest} {n : ℕ} {y : Config 2 n} {R : ℝ}

theorem partition_radius (hy : Function.Injective y) :
    ∃ R : ℝ, 0 < R ∧ R ≤ 1/16 ∧ ∀ i j, i ≠ j → 4*R < radius (y i - y j) := by
  have hg : ∀ᶠ R : ℝ in 𝓝[>] 0, ∀ i j, i ≠ j → 4*R < radius (y i - y j) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases h : i = j
    · exact .of_forall fun _ hij => (hij h).elim
    have hp := UniqueCFT.radius_pos_of_ne _ (sub_ne_zero.mpr (hy.ne h))
    have hb : 0 < radius (y i - y j)/4 := div_pos hp (by norm_num)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hb)] with R hR _
    linarith only [hR]
  have hsmall : ∀ᶠ R : ℝ in 𝓝[>] 0, R ≤ 1/16 :=
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1/16)).filter_mono nhdsWithin_le_nhds |>.mono
      fun _ h => h.le
  exact ((show ∀ᶠ R : ℝ in 𝓝[>] 0, 0 < R from self_mem_nhdsWithin).and
    (hsmall.and hg)).exists

theorem partition_support (hχ : Cutoff χ) (hi : ∀ i, y i ∈ inside (1/16))
    (hR : 0 < R) (hb : R ≤ 1/16) (hg : ∀ i j, i ≠ j → 4*R < radius (y i - y j))
    {x : Point 2} (hx : x ∈ tsupport ⇑(χ - ∑ i, rescale χ (y i) R hχ.compact hR)) :
    radius x < 1/4 ∧ ∀ i, R/8 < radius (x - y i) := by
  have hu (i) : radius x ≤ radius (x - y i) + radius (y i) := by
    simpa only [sub_zero] using radius_triangle x (y i) 0
  have hy (i) : radius (y i) < 1/16 := hi i
  constructor
  · by_contra! hh
    have hz : ∀ᶠ z in 𝓝 x, ∀ j, rescale χ (y j) R hχ.compact hR z = 0 :=
      eventually_all.mpr fun j => hχ.rescale_zero (y j) hR (by linarith only [hu j, hy j, hh, hb])
    apply (notMem_tsupport_iff_eventuallyEq.mpr ?_) hx
    filter_upwards [hχ.zero x hh, hz] with z he he'
    rw [sub_apply, sum_apply, he]
    simp only [he', Finset.sum_const_zero, sub_zero, Pi.zero_apply]
  intro i
  by_contra! hh
  have h₁ : radius x ≤ 1/8 := by linarith only [hu i, hy i, hh, hb]
  have hz : ∀ᶠ z in 𝓝 x, ∀ j, rescale χ (y j) R hχ.compact hR z =
      if j = i then 1 else 0 := by
    refine eventually_all.mpr fun j => ?_
    by_cases he : j = i
    · subst j
      simp only [ite_true]
      exact hχ.rescale_one (y i) hR hh
    simp only [ite_eq_right he]
    apply hχ.rescale_zero (y j) hR
    have hd := radius_triangle (y i) x (y j)
    rw [radius_sub (y i) x] at hd
    linarith only [hg i j (Ne.symm he), hd, hR, hh]
  apply (notMem_tsupport_iff_eventuallyEq.mpr ?_) hx
  filter_upwards [hχ.one x h₁, hz] with z he he'
  rw [sub_apply, sum_apply, he]
  simp [he']

end StressTensor.IsingIII.RadialSpin.Odd
