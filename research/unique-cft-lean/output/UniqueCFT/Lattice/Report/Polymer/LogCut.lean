module

public import UniqueCFT.Lattice.Report.Polymer.Tail
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Choose the truncation before weakening the final weight. The
choice works simultaneously on all alphabets. Every bounded function
of the truncated reading then costs at most twice its supremum bound. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Polymer.Controlled

open QFTModel.Ising3D Filter Radial
open scoped Classical Topology

variable {A : Type} {s m C B t : ℝ} {N k : ℕ}

theorem cut_atom (hk : Cover 0 (around 0 N) k) (ht : t^k ≤ 2)
    (a : A) (g : (Site → A) → ℂ) (hp : 0 ≤ B) (hb : ∀ x, ‖g x‖ ≤ B) :
    Controlled t (fun x => g (cut a N x)) (2*B) := by
  refine (Controlled.atom hk ?_ hp (fun x => hb _)).mono (mul_le_mul_of_nonneg_right ht hp)
  intro x y hxy
  have he : (around 0 N).restrict x = (around 0 N).restrict y :=
    funext fun i => hxy i i.property
  rw [cut,cut,he]

theorem choose_cut (hs : 1 < s) (hm : 0 < m) (hc : 0 < C) :
    ∃ (t : ℝ) (N k : ℕ), 1 < t ∧ t < s ∧ Cover 0 (around 0 N) k ∧ t^k ≤ 2 ∧
      (2*C*(t/s)^N) * (2*m⁻¹) ≤ 1/2 := by
  obtain ⟨v,hv,hv'⟩ := exists_between hs
  have hp := zero_lt_one.trans hv
  have hs' := hp.trans hv'
  have ht := ((tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hp.le hs'.le)
    ((div_lt_one hs').mpr hv')).const_mul (2*C)).mul_const (2*m⁻¹)
  rw [mul_zero,zero_mul] at ht
  obtain ⟨N,hN⟩ := (ht.eventually_le_const (show (0:ℝ) < 1/2 by norm_num)).exists
  obtain ⟨k,hk⟩ := Cover.finite 0 (around 0 N)
  have hu : Tendsto (fun t : ℝ => t^k) (𝓝[>] 1) (𝓝 (1^k)) :=
    (continuousAt_id.continuousWithinAt (s := Set.Ioi (1:ℝ)) |>.pow k).tendsto
  obtain ⟨t,ht₁,ht₂,ht₃⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 1, 1 < t from self_mem_nhdsWithin).and
    (((tendsto_id.mono_left nhdsWithin_le_nhds).eventually_lt_const hv).and
      (hu.eventually_le_const (by norm_num : (1:ℝ)^k < 2)))).exists
  refine ⟨t,N,k,ht₁,ht₂.trans hv',hk,ht₃,?_⟩
  exact le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (div_nonneg (zero_le_one.trans ht₁.le) hs'.le)
      (div_le_div_of_nonneg_right ht₂.le hs'.le) _) (by positivity)) (by positivity)) hN

end UniqueCFT.Report.Polymer.Controlled
end
