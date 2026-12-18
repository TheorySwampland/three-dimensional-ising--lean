module

public import StressTensor.Mirror.Probe
import NonzeroQFT.AtlasUpperCubeGeometry
import UniqueCFT.Lattice.TwoPoint.Pointwise

/-!
# A single coupling suffices to select the initial lattice length

Compare two fixed physical radii on that coupling. The unknown
normalization multiplies both inequalities by the same number. Then
freeze the selected integer length and iterate the uniform gain.
-/

@[expose] public section
noncomputable section
namespace StressTensor.Mirror

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT.Transfer UniqueCFT.Coupling UniqueCFT.Mixing
open ConstructiveQFT.Model.Ising3D.ScalingLimit (mem_box_iff_latticeRadius_le)
open scoped Topology RealInnerProductSpace

variable {B κ δ : ℝ}

theorem growth_of_seed {f : ℝ → ℝ} {s α : ℝ}
    (hB : 1 < B) (ha : 0 < α) (hs : 0 < s)
    (hp : ∀ t, s ≤ t → α * f t ≤ f (B*t) → 2*α * f (B*t) ≤ f (B*(B*t)))
    (hpos : 0 < f s) (hstart : α * f s ≤ f (B*s)) : Growth f B α := by
  apply growth_of_trigger hB ha
  · exact (eventually_ge_atTop s).mono fun _ ht => hp _ ht
  have hsteps (n : ℕ) : 0 < f (B^n*s) ∧ α * f (B^n*s) ≤ f (B*(B^n*s)) := by
    induction n with
    | zero => simpa using And.intro hpos hstart
    | succ n ih =>
      rw [pow_succ', mul_assoc]
      have hn := hp _ (le_mul_of_one_le_left hs.le (one_le_pow₀ hB.le)) ih.2
      have h₁ := (mul_pos ha ih.1).trans_le ih.2
      exact ⟨h₁, (mul_le_mul_of_nonneg_right (by linarith : α ≤ 2*α) h₁.le).trans hn⟩
  refine frequently_atTop.mpr fun R => ?_
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (R/s) hB
  exact ⟨B^n*s, ((div_lt_iff₀ hs).mp hn).le, hsteps n⟩

variable {ν : CriticalState} {p : NormalizationTest} {a b : ℕ → ℝ} {μ : FieldLaw}
    {Δ c : ℝ} {z : ℝ → NormalizationFactor} {D : Joint.ShellData μ}
    {hμ : IsSubsequentialScalingLimit ν p b μ} {hs : IsScaleCovariant μ Δ}
    {w : ℝ → Lp ℝ 2 μ.toMeasure} {k : Frame}

theorem uniform_seed (hf : IsFullScalingLimit ν p μ) (hs : IsScaleCovariant μ Δ)
    (hl : ProfileLine (LocalCharacter hμ k) δ w) (hpar : Admissible B κ δ) :
    ∀ᶠ s : ℝ in atTop, ∀ (S : Finset Site) (F : SpinConfiguration → ℝ) (hF : SpinLocal S F),
      Character k F → Inside s S →
      threshold B κ * magnitude ν hF s < magnitude ν hF (B*s) →
      Growth (magnitude ν hF) B (threshold B κ) := by
  obtain ⟨R, hr⟩ := eventually_atTop.mp (block_gain hf hs hl.line hpar)
  filter_upwards [eventually_ge_atTop R, eventually_gt_atTop (0:ℝ)] with s hb hp
  intro S F hF hk hi he
  apply growth_of_seed hpar.one_lt hpar.threshold_pos hp _ _ he.le
  · intro t ht
    exact hr _ (hb.trans ht) S F hF hk (hi.mono ht)
  · have hbt : s ≤ B*s := le_mul_of_one_le_left hp.le hpar.one_lt.le
    exact (mul_nonneg hpar.threshold_pos.le (norm_nonneg _)).trans_lt
      (he.trans_le (Q_antitone ν hF hi hbt))

theorem profile_step (hl : ProfileLine (LocalCharacter hμ k) δ w)
    (hpar : Admissible B κ δ) :
    threshold B κ * ‖w 1‖ < ‖w B‖ := by
  have hp := zero_lt_one.trans hpar.one_lt
  have h₁ : ‖w 1‖ ≤ 1 := by simpa using (hl.bound 1 one_pos).2
  refine (mul_le_of_le_one_right hpar.threshold_pos.le h₁).trans_lt
    (lt_of_lt_of_le ?_ (hl.bound B hp).1)
  rw [threshold, mul_pow, ← one_div, ← div_div]
  exact div_lt_div_of_pos_right (by linarith only [hpar.small]) (pow_pos hp _)

namespace Frame

variable (k : Frame) (P : Native.Response hμ hs)
    (V : Point 2 → ℝ → Lp ℝ 2 μ.toMeasure) (hn : P.W Native.face ≠ 0)

include hn in
theorem pair_step (hl : ProfileLine (LocalCharacter hμ k) δ (k.vector P))
    (hpar : Admissible B κ δ) (hf : Joint.ShellFusion (P.data V) Δ c) (hc : c ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ 4 * (k.stretch * t) ≤ 1 ∧
      threshold B κ * ‖k.difference (P.data V) 0 (k.stretch * t) 1‖ <
        ‖k.difference (P.data V) 0 (k.stretch * t) B‖ := by
  have h₁ := (k.fused P V hn hf 0 one_pos).norm
  have h₂ := (k.fused P V hn hf 0 (zero_lt_one.trans hpar.one_lt)).norm
  rw [UniqueCFT.Radial.shiftLp_zero, norm_smul] at h₁ h₂
  have hp : 0 < ‖c * (2 * ‖P.W Native.face‖)‖ :=
    norm_pos_iff.mpr (mul_ne_zero hc (mul_ne_zero two_ne_zero (norm_ne_zero_iff.mpr hn)))
  have hv := (h₁.const_mul (threshold B κ)).eventually_lt h₂
    (by rw [mul_left_comm]; exact mul_lt_mul_of_pos_left (profile_step hl hpar) hp)
  have hu : ∀ᶠ r : ℝ in 𝓝[>] 0, r < 1/4 :=
    (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).eventually_lt_const (by norm_num)
  obtain ⟨r, he, hu', hr⟩ := (hv.and (hu.and self_mem_nhdsWithin)).exists
  change 0 < r at hr
  refine ⟨r / k.stretch, div_pos hr k.stretch_pos, ?_, ?_⟩
  · rw [mul_div_cancel₀ _ k.stretch_pos.ne']
    linarith
  rw [mul_div_cancel₀ _ k.stretch_pos.ne']
  rw [norm_smul, norm_smul, mul_left_comm] at he
  exact lt_of_mul_lt_mul_left he (norm_nonneg _)

end Frame
end StressTensor.Mirror
end
