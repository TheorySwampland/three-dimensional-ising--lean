module

public import StressTensor.Route.Growth
import NonzeroQFT.AtlasUpperCubeGeometry

/-! Comparison between any two fixed centered axial lengths, including
the true nearest-neighbor stencil represented by length zero. -/

@[expose] public section
noncomputable section
namespace StressTensor.Route

open Filter QFTModel.Ising3D
open StressTensor.Mirror (forecast Growth Inside)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (mem_box_iff_latticeRadius_le)

theorem fixed_comparison :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧ ∀ (ν : CriticalState) (N M : ℤ), N ≠ M →
      ∀ (h f : ℕ), Comparison (c ^ (2 * (h+f)))
        (axialPair ν N M h h) (axialPair ν N M f f) := by
  obtain ⟨c,hc,hc',he⟩ := diagonal_comparison
  refine ⟨c,hc,hc',fun ν N M hne h f => ?_⟩
  have h₀ (k : ℕ) : Comparison (c ^ (2*k)) (axialPair ν N M k k) (axialPair ν N M 0 0) := by
    rcases Nat.eq_zero_or_pos k with rfl | hp
    · simpa only [mul_zero,pow_zero] using Comparison.refl (axial_nonneg ν hne 0 0)
    exact (he ν N M hne k 0 hp zero_le_one).2
  rw [Nat.mul_add,pow_add]
  exact (h₀ h).trans (h₀ f).symm

theorem fixed_pair_square (ν : CriticalState) {t : ℝ} {f N : ℕ}
    (ht : (max 1 f : ℕ) ≤ t) (hn : 2 * (⌊t⌋₊ + 1) ≤ N) :
    axialPair ν 0 N f f ≤ ‖forecast ν (J_box f) t‖^2 := by
  have hs : Inside t (box (max 1 f)) :=
    fun _ hi => (mem_box_iff_latticeRadius_le.mp hi).trans (Nat.le_floor ht)
  have he := forecast_square ν (J_box f) hs hn
  rw [shift_J] at he
  rw [axialPair,show axis 0 = 0 by simp [axis]]
  exact (le_abs_self _).trans he

theorem growth_fixed {ν : CriticalState} {h : ℕ} {B α K : ℝ}
    (hB : 1 < B) (ha : 0 < α)
    (hg : Growth (fun t => ‖forecast ν (J_box h) t‖) B α)
    (hk : 0 < K)
    (hp : ∀ᶠ t : ℝ in atTop, K * ‖forecast ν (J_box h) (4*t)‖ ^ 2 ≤
      axialPair ν 0 (distance t) h h) (f : ℕ) :
    Growth (fun t => ‖forecast ν (J_box f) t‖) B α := by
  obtain ⟨c,hc,_,he⟩ := fixed_comparison
  have hd := pow_pos hc (2 * (h+f))
  apply hg.compare hB ha (by norm_num : (0 : ℝ) < 4) (Real.sqrt_pos.mpr (mul_pos hd hk))
  filter_upwards [hp, eventually_ge_atTop (1 : ℝ), eventually_ge_atTop ((max 1 f : ℕ) : ℝ)]
    with t ht ht' hf
  have hn := distance_lower ht'
  have hx := he ν 0 (distance t) (by omega) h f
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [mul_pow, Real.sq_sqrt (mul_pos hd hk).le, mul_assoc]
  exact (mul_le_mul_of_nonneg_left ht hd.le).trans (hx.lower.trans (fixed_pair_square ν hf hn))

end StressTensor.Route
end
