module

public import UniqueCFT.Analysis.Rigidity.Chain.Step
public import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Maintaining the radial, horizontal and observation bounds for
a further positive time. Zero radii stay exactly zero. An arbitrarily
small slack is allowed in the other two estimates. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Chain.Speed

open Filter Set Metric
open scoped Topology RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x y u : E} {t ε C : ℝ} {F : E → ℝ}

private theorem advance_scalar {f : ℝ → ℝ} {d a b : ℝ}
    (hf : HasDerivAt f d 0) (ha : f 0 ≤ a) (hb : f 0 = a → d < b) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), f s ≤ a+s*b := by
  rcases ha.eq_or_lt with he|he
  · filter_upwards [self_mem_nhdsWithin,
      hf.tendsto_slope_zero_right.eventually (eventually_lt_nhds (hb he))] with s hs hv
    have hs' : 0 < s := hs
    rw [zero_add,smul_eq_mul,inv_mul_lt_iff₀ hs',he] at hv
    linarith only [hv]
  have h : ContinuousAt (fun s : ℝ => a+s*b) 0 :=
    continuousAt_const.add (continuousAt_id.mul continuousAt_const)
  exact ((hf.continuousAt.eventually_lt h (by simpa using he)).mono
    fun _ hx => hx.le).filter_mono nhdsWithin_le_nhds

theorem ray (y u : E) : HasDerivAt (fun s : ℝ => y+s • u) u 0 := by
  simpa only [one_smul,id_eq] using
    ((hasDerivAt_id (0:ℝ)).smul_const u).const_add y

theorem radius (ht : t < 1)
    (hy : ‖y‖^2 ≤ (1-t/2)*‖x‖^2)
    (hu : ‖u‖ ≤ C*‖y‖) (hi : ⟪y,u⟫ ≤ -‖y‖^2/2) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ‖y+s • u‖^2 ≤ (1-(t+s)/2)*‖x‖^2 := by
  by_cases hx : x = 0
  · rw [hx,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero] at hy
    have hy' : y = 0 := norm_eq_zero.mp (by nlinarith)
    rw [hy',norm_zero,mul_zero] at hu
    have hu' : u = 0 := norm_eq_zero.mp (le_antisymm hu (norm_nonneg _))
    simp [hx,hy',hu']
  have hh : HasDerivAt (fun s : ℝ => ‖y+s • u‖^2) (2*⟪y,u⟫) 0 := by
    simpa only [zero_smul,add_zero] using (ray y u).norm_sq
  have hh' := advance_scalar (a := (1-t/2)*‖x‖^2) (b := -‖x‖^2/2) hh
    (by simpa using hy) (fun he => by
      simp only [zero_smul,add_zero] at he
      have hp := mul_pos (sub_pos.mpr ht) (sq_pos_of_pos (norm_pos_iff.mpr hx))
      linarith only [he,hi,hp])
  exact hh'.mono fun s hs => by linarith only [hs]

theorem edge (ht : t < 1) (ht' : 0 ≤ t) (hε : 0 < ε)
    (hy : ‖y‖^2 ≤ (1-t/2)*‖x‖^2+t*ε) (hi : ⟪y,u⟫ ≤ -‖y‖^2/2) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ‖y+s • u‖^2 ≤ (1-(t+s)/2)*‖x‖^2+(t+s)*ε := by
  have hh : HasDerivAt (fun s : ℝ => ‖y+s • u‖^2) (2*⟪y,u⟫) 0 := by
    simpa only [zero_smul,add_zero] using (ray y u).norm_sq
  have hh' := advance_scalar (a := (1-t/2)*‖x‖^2+t*ε) (b := -‖x‖^2/2+ε) hh
    (by simpa using hy) (fun he => by
      simp only [zero_smul,add_zero] at he
      have hp := mul_nonneg (sub_pos.mpr ht).le (sq_nonneg ‖x‖)
      linarith only [he,hi,hp,hε,mul_nonneg ht' hε.le])
  exact hh'.mono fun s hs => by linarith only [hs]

theorem value (hf : DifferentiableAt ℝ F y) (hε : 0 < ε)
    (hy : F y ≤ F x+t*ε) (hu : fderiv ℝ F y u ≤ 0) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), F (y+s • u) ≤ F x+(t+s)*ε := by
  have hd : HasDerivAt (fun s : ℝ => F (y+s • u)) (fderiv ℝ F y u) 0 :=
    hf.hasFDerivAt.comp_hasDerivAt_of_eq _ (ray y u) (by simp)
  have he := advance_scalar (a := F x+t*ε) (b := ε) hd (by simpa using hy)
    (fun _ => hu.trans_lt hε)
  exact he.mono fun s hs => by linarith only [hs]

end UniqueCFT.Rigidity.Chain.Speed
end
