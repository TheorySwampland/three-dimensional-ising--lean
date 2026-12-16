module

public import UniqueCFT.Lattice.Loop.Retained

/-! Compare aperture i with the coarser aperture at half its index.
Both converge in the iterated filter. Their ratio tends to zero, so
the positive cap remainder disappears without a uniform bound on the
full straight slope. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.Loop

open MeasureTheory Set Filter Real QFTModel.Ising3D Entropy.Sweep FiniteArm
open scoped Topology

variable {ν : CriticalState} {P : AngularProfile} {C : ℝ} {t : ℕ → ℝ}

theorem half_index :
    Tendsto (fun ij : ℕ × ℕ => (ij.1 / 2, ij.2)) iteratedTail iteratedTail := by
  have ht : Tendsto (fun i : ℕ => i / 2) atTop atTop :=
    (map_div_atTop_eq_nat 2 (by norm_num)).le
  intro U hU
  exact eventually_curry_iff.mpr (ht.eventually (eventually_curry_iff.mp hU))

theorem scale_ratio (P : AngularProfile) :
    Tendsto (fun ij : ℕ × ℕ => P.scale ij.1 / P.scale (ij.1 / 2)) iteratedTail (𝓝 0) := by
  have hf : Tendsto (Prod.fst : ℕ × ℕ → ℕ) iteratedTail atTop :=
    tendsto_fst.mono_left curry_le_prod
  have hh : Tendsto (fun i : ℕ => i - i / 2) atTop atTop := by
    apply tendsto_atTop.2
    intro n
    filter_upwards [eventually_ge_atTop (2*n)] with i hi
    omega
  have ht := (P.small.mono_right nhdsWithin_le_nhds).comp (hh.comp hf)
  have hu := ht.div_const P.η
  rw [zero_div] at hu
  apply hu.congr
  intro ij
  have he := P.bounds.scale.ne'
  simp only [Function.comp_apply, AngularProfile.scale, AngularProfile.aperture,
    Nat.cast_sub (Nat.div_le_self _ _), mul_div_cancel_left₀ _ he,
    mul_div_mul_left _ _ he, ← exp_sub]
  congr 1
  ring

theorem RetainedLimit.cap (h : RetainedLimit ν P C t) :
    Tendsto (fun ij => capMean ν P.α P.p (P.scale ij.1) (t ij.2)) iteratedTail (𝓝 0) := by
  obtain ⟨B,_,hb⟩ := h.bounded
  have hp := h.reserve.power
  have ht := (scale_ratio P).rpow_const (p := P.p) (Or.inr hp.le)
  rw [zero_rpow hp.ne'] at ht
  have hv := ((h.error.add (h.error.comp half_index)).const_mul 2).add
    ((ht.const_mul 4).mul_const B)
  rw [add_zero,mul_zero,mul_zero,zero_mul,add_zero] at hv
  refine squeeze_zero' (Eventually.of_forall fun ij =>
    capMean_nonneg ν P.kernel _ (P.admissible ij.1).1 _) ?_ hv
  filter_upwards [hb] with ij hj
  have he := P.admissible ij.1
  have hd := P.admissible (ij.1 / 2)
  have hm := P.antitone (Nat.cast_le.mpr (Nat.div_le_self ij.1 2))
  apply (capMean_bound ν P.kernel h.reserve (by linarith only [h.exponent]) he hd hm
    (t ij.2)).trans
  apply add_le_add _ (mul_le_mul_of_nonneg_left hj
    (mul_nonneg (by norm_num) (rpow_nonneg (div_pos he.1 hd.1).le _)))
  apply mul_le_mul_of_nonneg_left _ two_pos.le
  have h₁ := (abs_le.mp (reading_difference ν h.reserve t ij)).2
  have h₂ := (abs_le.mp (reading_difference ν h.reserve t (ij.1 / 2,ij.2))).1
  simp only [Function.comp_apply] at *
  linarith only [h₁,h₂]

end UniqueCFT.Selection.Loop
end
