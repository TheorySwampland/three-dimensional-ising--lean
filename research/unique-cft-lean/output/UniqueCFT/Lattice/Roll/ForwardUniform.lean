module

public import UniqueCFT.Lattice.Roll.ForwardRadius
public import UniqueCFT.Lattice.Loop.ContactPrice
public import UniqueCFT.Lattice.Curve.BridgeBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! One terminal contact on the original mesh pays simultaneously
for all the sweeps at bounded physical radii and bounded time shifts.
Its radius in normalized disk coordinates is varied inversely with
the physical scale, so it stays within a compact positive interval. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Roll

open Set Metric Real Filter MeasureTheory Entropy Entropy.Sweep
open Entropy.Sweep.Inner.Saturation Entropy.Sweep.ArcLoop
open QFTModel.Ising3D (CriticalState)
open scoped Topology

variable {ν : CriticalState} {t : ℕ → ℝ} {q : ℝ → ℝ → ℝ} {x κ c : ℝ}

theorem port_antitone {r s : ℝ} (hr : 0 < r) (hs : r ≤ s) :
    portPrice s ≤ portPrice r := by
  have hs' := hr.trans_le hs
  have hd : 0 < r^2/200 := by positivity
  have he : 0 < s^2/200 := by positivity
  have hu := div_le_div_of_nonneg_right (pow_le_pow_left₀ hr.le hs 2)
    (by norm_num : (0:ℝ) ≤ 200)
  have ht := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 20) hd hu
  unfold portPrice
  rw [add_div,add_div (20:ℝ),mul_div_cancel_right₀ _ he.ne',mul_div_cancel_right₀ _ hd.ne']
  exact add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (add_le_add le_rfl (add_le_add ht le_rfl)) 2) (by norm_num)) le_rfl

theorem twin_uniform (hg : ∀ᵐ r ∂volume.restrict (Ioi (0:ℝ)), AtRadius ν t q r)
    (hc : 0 < c) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop,
      ∀ v ∈ Icc (-1:ℝ) 1, ∀ r ∈ Icc (1/2:ℝ) 2, ∃ ρ ∈ Ioc 0 (1/2000000), 40*ρ ≤ c ∧
        ∀ ⦃U V : Set ℂ⦄ ⦃η : ℝ⦄, Twin η ρ U V → IsOpen U → IsOpen V →
          Curve.reading (planeEntropy ν) (exp (t n+v)*r) (ball 0 1) U V ≤ C := by
  let m := exp (-1)*(1/2)
  let M := exp 1*2
  have hm : 0 < m := by unfold m; positivity
  have hM : 0 < M := by unfold M; positivity
  obtain ⟨R,hR,ha⟩ := small_radius hg (show 0 < min (c/40) (1/2000000)*m by positivity)
  obtain ⟨D,hD,hd⟩ := Curve.exists_bridge_reading ν
  let E := max D (q 3 3 + 1)
  have hE : q 3 3 < E := (lt_add_one _).trans_le (le_max_right _ _)
  have hp := hD.trans_le (show D ≤ E from le_max_left _ _)
  refine ⟨portPrice (R/M)*E,mul_pos (one_pos.trans_le (portPrice_one _)) hp,?_⟩
  filter_upwards [(ha.contact 3 3 (by norm_num) (by norm_num)).eventually_le_const hE]
    with n hn v hv r hr
  let u := exp v*r
  have hu : m ≤ u := mul_le_mul (exp_le_exp.mpr hv.1) hr.1 (by norm_num) (exp_pos _).le
  have hu' : u ≤ M := mul_le_mul (exp_le_exp.mpr hv.2) hr.2
    (by linarith only [hr.1]) (exp_pos _).le
  have hu₀ := hm.trans_le hu
  let ρ := R/u
  have hρ : 0 < ρ := div_pos hR.1 hu₀
  have hl : R/M ≤ ρ := div_le_div_of_nonneg_left hR.1.le hu₀ hu'
  have hh : ρ < min (c/40) (1/2000000) := (div_lt_iff₀ hu₀).mpr
    (hR.2.trans_le (mul_le_mul_of_nonneg_left hu (by positivity)))
  refine ⟨ρ,⟨hρ,(lt_min_iff.mp hh).2.le⟩,by linarith only [(lt_min_iff.mp hh).1],?_⟩
  intro U V η p ho he
  have hw := p.windows ho he
  have hN : 0 < exp (t n+v)*r := by rw [exp_add,mul_assoc]; exact mul_pos (exp_pos _) hu₀
  have ht : exp (t n+v)*r*ρ = exp (t n)*R := by
    rw [exp_add,mul_assoc (exp (t n))]
    change exp (t n)*u*(R/u) = _
    field_simp
  have hb : ∀ s : ℝ, 0 < s → s = ρ →
      contact (planeEntropy ν) (exp (t n+v)*r*s) (exp (t n+v)*r*(3*s))
        (exp (t n+v)*r*(3*s)) ≤ E := by
    rintro _ _ rfl
    rw [mul_left_comm _ (3:ℝ),ht]
    exact hn
  have hle := hd hN hb (le_max_left _ _) (p.bridge (show ρ = ρ from rfl))
    hw.base_window hw.left_window hw.right_window
  rw [portPrice_eq _ rfl rfl rfl] at hle
  exact hle.trans (mul_le_mul_of_nonneg_right (port_antitone (div_pos hR.1 hM) hl) hp.le)

theorem roll_uniform (hg : ∀ᵐ r ∂volume.restrict (Ioi (0:ℝ)), AtRadius ν t q r)
    (hx : x ∈ Ioc 0 (1/32)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∀ v ∈ Icc (-1:ℝ) 1, ∀ r ∈ Icc (1/2:ℝ) 2,
      ∀ d ∈ Icc (3/2:ℝ) 3, ∀ ψ ≤ 2*π/3, ∀ k ≥ 0, ∀ h, k+h ≤ x/2 →
        Curve.reading (planeEntropy ν) (exp (t n+v)*r) (ball 0 1)
          (front d k h) (g (-x) '' rear d ψ) ≤ C := by
  obtain ⟨C,hC,hu⟩ := twin_uniform hg hx.1
  refine ⟨C,hC,?_⟩
  filter_upwards [hu] with n hn v hv r hr d hd ψ hp k hk h hh
  obtain ⟨ρ,hρ,he,hf⟩ := hn v hv r hr
  have hx' : |-x| ≤ 1/32 := by rw [abs_neg,abs_of_pos hx.1]; exact hx.2
  exact hf (front_twin hd hp hx hk hh hρ he) (open_front _ _ _) (image_rear_open hd hx' ψ)

theorem linear_uniform (hg : ∀ᵐ r ∂volume.restrict (Ioi (0:ℝ)), AtRadius ν t q r)
    (hκ : κ ∈ Ioc 0 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∀ v ∈ Icc (-1:ℝ) 1, ∀ r ∈ Icc (1/2:ℝ) 2,
      ∀ d ∈ Icc (3/2:ℝ) 3, ∀ ψ ≤ 2*π/3, ∀ x ∈ Ioc 0 (κ/2048), ∀ h, h ≤ x/2 →
        Curve.reading (planeEntropy ν) (exp (t n+v)*r) (ball 0 1)
          (linear κ h) (g x '' rear d ψ) ≤ C := by
  obtain ⟨C,hC,hu⟩ := twin_uniform hg hκ.1
  refine ⟨C,hC,?_⟩
  filter_upwards [hu] with n hn v hv r hr d hd ψ hp x hx h hh
  obtain ⟨ρ,hρ,he,hf⟩ := hn v hv r hr
  have hx' : |x| ≤ 1/32 := by rw [abs_of_pos hx.1]; linarith only [hx.2,hκ.2]
  exact hf (linear_twin hd hp hκ hx hh hρ he) (open_linear _ _) (image_rear_open hd hx' ψ)

end UniqueCFT.Geometry.Roll
end
