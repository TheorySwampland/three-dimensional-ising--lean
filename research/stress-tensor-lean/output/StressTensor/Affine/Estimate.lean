module

public import StressTensor.Affine.Power
public import StressTensor.Affine.Grid

/-! The three losses in the finite-window estimate at a simultaneous
pair of actual lattice widths. In particular the translation error
survives both the order average and the cutoff change until this step. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.Unit (width width_pos width_upper width_ratio width_tendsto Regime cutoff_sublinear)
open scoped Topology

/-- The two finite cell scales and cutoffs are chosen independently. -/
structure Admissible (r c R : ℝ) (s t : ℕ) (M L : ℝ) : Prop where
  radius : 1 ≤ R
  odd : Odd s
  odd' : Odd t
  large : r ≤ (s : ℝ)
  ordered : (s : ℝ) ≤ t
  comparable : (t : ℝ) ≤ 3 * s
  small : (t : ℝ) / R ≤ c
  cutoff : 4 ≤ M
  cutoff' : 4 ≤ L
  fits : s * M ≤ R / 16
  fits' : t * L ≤ R / 16

/-- Finite right side of window (2) with the translation estimate (9)
from the power-width argument. -/
def loss (η κ : ℝ) (N : ℕ) (R s t M L : ℝ) :=
  (t / R) ^ η + (R / t)^3 * (M ^ (-(N : ℝ)) + L ^ (-(N : ℝ))) +
    (R / t)^4 * s ^ (-κ)

def WindowComparison (X : ℝ → ℕ → ℝ → ℝ) (η κ : ℝ) : Prop :=
  ∀ N : ℕ, ∃ B r c : ℝ, 0 ≤ B ∧ 0 < c ∧
    ∀ R s t M L, Admissible r c R s t M L →
      |X R t L - X R s M| ≤ B * loss η κ N R s t M L

variable {l ω δ η κ τ R S : ℝ} {N : ℕ} (h : Regime l ω δ τ)

include h in
theorem ratio_tendsto : Tendsto (fun R => R / width l R) atTop atTop := by
  have ht : Tendsto (fun R : ℝ => 2 * R ^ (-l)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop h.width_pos).const_mul 2
  have hu : Tendsto (fun R => width l R / R) atTop (𝓝[>] 0) := by
    have hp : ∀ᶠ R : ℝ in atTop, 0 < width l R / R :=
      (eventually_gt_atTop 0).mono fun R hR => div_pos (width_pos _ _) hR
    refine tendsto_nhdsWithin_iff.mpr ⟨squeeze_zero' (hp.mono fun _ e => e.le) ?_ ht, hp⟩
    filter_upwards [eventually_ge_atTop 1] with R hR
    exact width_ratio (zero_lt_one.trans_le hR) (width_upper h.width_lt_one.le hR)
  simpa only [Function.comp_def, inv_div] using tendsto_inv_nhdsGT_zero.comp hu

include h in
theorem cutoff_tendsto : Tendsto (cutoff l ω) atTop atTop :=
  (tendsto_rpow_atTop h.cutoff_pos).comp (ratio_tendsto h)

include h in
theorem eventual_admissible (r : ℝ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ R : ℝ in atTop, ∀ S, R ≤ S → S ≤ 2 * R →
      Admissible r c R (side l R) (side l S) (cutoff l ω R) (cutoff l ω S) := by
  have hsmall : Tendsto (fun R : ℝ => 3 * R ^ (-l)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop h.width_pos).const_mul 3
  have hsub : ∀ᶠ R : ℝ in atTop, width l R * cutoff l ω R ≤ (1/32:ℝ) * R :=
    cutoff_sublinear (s := width l) (K := 1) (D := 2) h.width_pos h.cutoff_lt_one one_pos
      ((eventually_ge_atTop 1).mono fun R hR =>
        ⟨width_pos l R, width_upper h.width_lt_one.le hR⟩)
      (Eventually.of_forall fun R => by simp [cutoff]) (by norm_num)
  obtain ⟨r₀, hr⟩ := eventually_atTop.1
    (hsub.and ((cutoff_tendsto h).eventually (eventually_ge_atTop 4)))
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop r₀, hsmall.eventually_le_const hc,
    width_bounds h.width_pos h.width_lt_one,
    (width_tendsto h.width_lt_one).eventually (eventually_ge_atTop r)]
    with R hR hr₀ hsm hw hr' S hrs hs
  obtain ⟨_, hu, hv, hx⟩ := hw S hrs hs
  have ha := hr R hr₀
  have hb := hr S (hr₀.trans hrs)
  refine ⟨hR, side_odd _ _, side_odd _ _, hr', hu, hv,
    (width_ratio (zero_lt_one.trans_le hR) hx).trans hsm, ha.2, hb.2, ?_, ?_⟩
  · rw [side_cast]
    linarith only [ha.1, hR]
  rw [side_cast]
  linarith only [hb.1, hs]

include h in
theorem loss_bound (hη : 0 < η) (hκ : 0 < κ) (hτ : τ ≤ l * η)
    (ht : τ ≤ (1-l)*κ - 4*l) (hN : 3 + η ≤ ω * N) :
    ∀ᶠ R : ℝ in atTop, ∀ S, R ≤ S → S ≤ 2 * R →
      loss η κ N R (width l R) (width l S) (cutoff l ω R) (cutoff l ω S) ≤
        (3 * (3 : ℝ) ^ η + 16 * (1/2 : ℝ)^(-κ)) * R ^ (-τ) := by
  filter_upwards [width_bounds h.width_pos h.width_lt_one, eventual_admissible h 1 one_pos]
    with R hw he S hrs hs
  obtain ⟨h₁,h₂,_,h₃⟩ := hw S hrs hs
  have ha := he S hrs hs
  have htail := tail_loss (zero_lt_one.trans_le ha.radius) hrs (width_pos _ _) h₂
    ha.small h.cutoff_pos hN
  have hwin := window_loss ha.radius hη hτ (width_pos _ _) h₃
  have htr := translation_loss ha.radius hκ ht h₁ h₂
  unfold loss cutoff
  linarith only [htail, hwin, htr]

include h in
theorem window_change {X : ℝ → ℕ → ℝ → ℝ}
    (hx : WindowComparison X η κ) (hη : 0 < η) (hκ : 0 < κ)
    (hτ : τ ≤ l * η) (ht : τ ≤ (1-l)*κ - 4*l) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ R : ℝ in atTop, ∀ S, R ≤ S → S ≤ 2 * R →
      |X R (side l S) (cutoff l ω S) - X R (side l R) (cutoff l ω R)| ≤ C * R ^ (-τ) := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((3 + η) / ω)
  have he : 3 + η ≤ ω * n := (div_lt_iff₀' h.cutoff_pos).mp hn |>.le
  obtain ⟨B, r, c, hb, hc, hx'⟩ := hx n
  refine ⟨B * (3 * (3 : ℝ) ^ η + 16 * (1/2 : ℝ)^(-κ)), by positivity, ?_⟩
  filter_upwards [eventual_admissible h r hc, loss_bound h hη hκ hτ ht he]
    with R ha hw S hrs hs
  exact (hx' _ _ _ _ _ (ha S hrs hs)).trans
    ((mul_le_mul_of_nonneg_left (hw S hrs hs) hb).trans_eq (mul_assoc _ _ _).symm)

end StressTensor.Affine
end
