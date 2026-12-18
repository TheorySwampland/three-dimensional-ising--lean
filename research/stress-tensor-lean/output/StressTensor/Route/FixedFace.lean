module

public import StressTensor.Route.Fixed
import NonzeroQFT.AtlasUpperCubeGeometry
import NonzeroQFT.BalancedLowerActual

/-! Transfer a long positive-length face pair to any fixed square.
The last step to the true four-face average still uses the diamond
estimate. For positive lengths every step is reversible. -/

@[expose] public section
noncomputable section
namespace StressTensor.Route

open Filter QFTModel.Ising3D
open StressTensor.Mirror (forecast Growth Inside)
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (criticalBeta_pos mem_box_iff_latticeRadius_le)

namespace Rule

variable (r : Rule criticalBeta) (ν : CriticalState) {N M : ℤ} (hne : N ≠ M)

include hne

theorem face_to_one {h : ℕ} (hp : 0 < h) (k : ℕ) :
    Comparison (r.faceRate ^ h) (facePair ν N M h k) (facePair ν N M 1 k) := by
  induction h, hp using Nat.le_induction with
  | base =>
    rw [pow_one]
    exact (Comparison.refl (face_nonneg ν hne 1 k)).weaken r.faceRate_pos.le r.faceRate_lt.le
  | succ h hp ih =>
    rw [pow_succ']
    refine Comparison.trans ?_ ih
    refine Comparison.limit (tendsto_faceAvg ν N M (h+1) k) (tendsto_faceAvg ν N M h k) ?_
    filter_upwards [eventually_ge_atTop N.natAbs, eventually_ge_atTop M.natAbs,
      eventually_ge_atTop (h+1), eventually_ge_atTop k] with R hN hM hh hk
    exact r.face_step hN hh hp (face_away hne.symm hM hk (by omega))

theorem face_transfer {h : ℕ} (hp : 0 < h) (f k : ℕ) :
    r.faceRate ^ (h+f) * facePair ν N M h k ≤ facePair ν N M f k := by
  rcases Nat.eq_zero_or_pos f with rfl | hf
  · exact (r.face_single ν hne hp k).2
  rw [pow_add]
  exact ((r.face_to_one ν hne hp k).trans (r.face_to_one ν hne hf k).symm).lower

theorem face_transfer_both {h : ℕ} (hp : 0 < h) (f : ℕ) :
    r.faceRate ^ (2*(h+f)) * facePair ν N M h h ≤ facePair ν N M f f := by
  have hl := r.face_transfer ν hne hp f h
  have hr := r.face_transfer ν hne.symm hp f f
  rw [facePair_comm ν M N h f, facePair_comm ν M N f f] at hr
  rw [two_mul,pow_add,mul_assoc]
  exact (mul_le_mul_of_nonneg_left hl (pow_nonneg r.faceRate_pos.le _)).trans hr

end Rule

theorem fixed_face_comparison :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧ ∀ (ν : CriticalState) (N M : ℤ), N ≠ M →
      ∀ (h f : ℕ), 0 < h → c ^ (2 * (h+f)) * facePair ν N M h h ≤ facePair ν N M f f := by
  obtain ⟨r⟩ := Rule.exists_rule (β := criticalBeta) criticalBeta_pos
  exact ⟨r.faceRate,r.faceRate_pos,r.faceRate_lt,
    fun ν _ _ hne _ f hp => r.face_transfer_both ν hne hp f⟩

theorem fixed_face_square (ν : CriticalState) {t : ℝ} {f N : ℕ}
    (ht : (max 1 f : ℕ) ≤ t) (hn : 2 * (⌊t⌋₊ + 1) ≤ N) :
    facePair ν 0 N f f ≤ ‖forecast ν (Jface_box f) t‖^2 := by
  have hs : Inside t (box (max 1 f)) :=
    fun _ hi => (mem_box_iff_latticeRadius_le.mp hi).trans (Nat.le_floor ht)
  have he := forecast_square ν (Jface_box f) hs hn
  rw [shift_Jface] at he
  rw [facePair,show axis 0 = 0 by simp [axis]]
  exact (le_abs_self _).trans he

theorem growth_fixed_face {ν : CriticalState} {h : ℕ} {B α K : ℝ}
    (hB : 1 < B) (ha : 0 < α) (hh : 0 < h)
    (hg : Growth (fun t => ‖forecast ν (Jface_box h) t‖) B α)
    (hk : 0 < K)
    (hp : ∀ᶠ t : ℝ in atTop, K * ‖forecast ν (Jface_box h) (4*t)‖ ^ 2 ≤
      facePair ν 0 (distance t) h h) (f : ℕ) :
    Growth (fun t => ‖forecast ν (Jface_box f) t‖) B α := by
  obtain ⟨c,hc,_,he⟩ := fixed_face_comparison
  have hd := pow_pos hc (2 * (h+f))
  apply hg.compare hB ha (by norm_num : (0 : ℝ) < 4) (Real.sqrt_pos.mpr (mul_pos hd hk))
  filter_upwards [hp, eventually_ge_atTop (1 : ℝ), eventually_ge_atTop ((max 1 f : ℕ) : ℝ)]
    with t ht ht' hf
  have hn := distance_lower ht'
  have hx := he ν 0 (distance t) (by omega) h f hh
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [mul_pow, Real.sq_sqrt (mul_pos hd hk).le, mul_assoc]
  exact (mul_le_mul_of_nonneg_left ht hd.le).trans (hx.trans (fixed_face_square ν hf hn))

end StressTensor.Route
end
