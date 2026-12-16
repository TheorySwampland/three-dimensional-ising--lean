module

public import UniqueCFT.Selection.Excursion
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Choose

/-! Comparing continuous time and discrete visits.
A one-sided derivative bound permits passage from sampled oscillations
to real windows. The intermediate point supplied by the mean value theorem
has both small derivative and small oscillation. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection

open Filter Set
open scoped Topology

/-- Restriction to nonnegative integer times. -/
def sample (M : ℝ → ℝ) : ℕ → ℝ := fun n => M n

/-- A differentiable potential with a one-sided loss bound on a tail. -/
structure SlopeControl (M : ℝ → ℝ) (T : ℕ) (e : ℝ) : Prop where
  diff : ∀ t : ℝ, (T : ℝ) ≤ t → DifferentiableAt ℝ M t
  lower : ∀ t : ℝ, (T : ℝ) ≤ t → -e ≤ deriv M t

section Table

variable {M : ℝ → ℝ} {p T L : ℕ} {e δ τ : ℝ}

/-- Lower bound for a difference when the derivative is large on the interval. -/
theorem SlopeControl.growth (h : SlopeControl M T e)
    {a b c : ℝ} (ha : (T : ℝ) ≤ a) (hab : a ≤ b)
    (hc : ∀ t ∈ Ioo a b, c ≤ deriv M t) :
    c * (b - a) ≤ M b - M a := by
  rcases hab.eq_or_lt with rfl | hab
  · simp
  obtain ⟨t, ht, he⟩ := exists_deriv_eq_slope M hab
    (fun x hx => (h.diff _ (ha.trans hx.1)).continuousAt.continuousWithinAt)
    (fun x hx => (h.diff _ (ha.trans hx.1.le)).differentiableWithinAt)
  exact (le_div_iff₀ (sub_pos.mpr hab)).mp ((hc t ht).trans_eq he)

/-- Integrate the one-sided derivative bound on a subinterval. -/
theorem SlopeControl.loss (h : SlopeControl M T e)
    {a b : ℝ} (ha : (T : ℝ) ≤ a) (hab : a ≤ b) :
    M a ≤ M b + (b - a) * e := by
  have h' := h.growth ha hab (c := -e) (fun t ht => h.lower t (ha.trans ht.1.le))
  linarith only [h']

/-- The sampled potential inherits the lower one-step bound. -/
theorem SlopeControl.sample_lower (h : SlopeControl M T e) :
    LowerSlope (sample M) T e := by
  intro n hn
  have h' := h.loss (a := (n : ℝ)) (b := n + 1) (Nat.cast_le.mpr hn)
    (le_add_of_nonneg_right zero_le_one)
  simpa [sample] using h'

/-- A fixed interval of strict increase at each visit gives a sampled
gain despite the possible loss on the rest of the unit interval. -/
theorem SlopeControl.visit_bounds (h : SlopeControl M T e)
    {V : ℕ → Prop} (he : 0 ≤ e) (hτ : 0 ≤ τ) (hτ' : τ ≤ 1)
    (herr : e ≤ δ * τ / 2)
    (hub : CofinalBound (sample M))
    (hgain : ∀ n : ℕ, T ≤ n → V n → ∀ t ∈ Ioo (n : ℝ) (n + τ), δ ≤ deriv M t) :
    VisitBounds V (sample M) T (δ * τ / 2) := by
  refine ⟨hub, ?_⟩
  intro n hn hv
  have ht : (T : ℝ) ≤ n := Nat.cast_le.mpr hn
  have h₁ := h.growth ht (le_add_of_nonneg_right hτ) (hgain n hn hv)
  have h₂ := h.loss (ht.trans (le_add_of_nonneg_right hτ)) (add_le_add_right hτ' n)
  simp only [sample, Nat.cast_add, Nat.cast_one]
  linarith only [h₁, h₂, herr, mul_nonneg hτ he]

/-- On a real window, the lower slope controls the loss since its left
endpoint and the loss until its right endpoint. -/
theorem SlopeControl.real_window (h : SlopeControl M T e)
    (he : 0 ≤ e) (hp : T + 2 * L ≤ p)
    (hq : Quiet (sample M) p (2 * L) (6 * (L : ℝ) * e))
    {t : ℝ} (ht : |t - (p : ℝ)| ≤ 2 * L) :
    |M t - M p| ≤ 10 * (L : ℝ) * e := by
  have hL : 2 * L ≤ p := by omega
  have hl := hq (p - 2 * L) (by omega) (by omega)
  have hr := hq (p + 2 * L) (by omega) le_rfl
  simp only [sample, Nat.cast_add, Nat.cast_sub hL, Nat.cast_mul, Nat.cast_ofNat] at hl hr
  have hbar : (T : ℝ) + 2 * L ≤ p := by exact_mod_cast hp
  obtain ⟨hta, htb⟩ := abs_le.mp ht
  have h₁ := h.loss (a := (p : ℝ) - 2 * L) (b := t) (by linarith) (by linarith)
  have h₂ := h.loss (a := t) (b := (p : ℝ) + 2 * L) (by linarith) (by linarith)
  apply abs_le.mpr
  constructor
  · linarith only [h₁, (abs_le.mp hl).1, mul_le_mul_of_nonneg_right htb he]
  · linarith only [h₂, (abs_le.mp hr).2, mul_le_mul_of_nonneg_right hta he]

/-- Move at most one unit forward to make the derivative small.
The remaining real window has radius L. -/
theorem SlopeControl.select_time (h : SlopeControl M T e)
    (he : 0 ≤ e) (hL : 0 < L) (hp : T + 2 * L ≤ p)
    (hq : Quiet (sample M) p (2 * L) (6 * (L : ℝ) * e)) :
    ∃ t ∈ Icc (p : ℝ) (p + 1), |deriv M t| ≤ 6 * (L : ℝ) * e ∧
      |M t - M p| ≤ 10 * (L : ℝ) * e ∧
      ∀ u : ℝ, |u - t| ≤ (L : ℝ) → |M u - M t| ≤ 20 * (L : ℝ) * e := by
  have ht : (T : ℝ) ≤ p := Nat.cast_le.mpr (by omega)
  have h1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  obtain ⟨t, htp, hd⟩ := exists_deriv_eq_slope M (a := (p : ℝ)) (b := p + 1)
    (by linarith)
    (fun x hx => (h.diff _ (ht.trans hx.1)).continuousAt.continuousWithinAt)
    (fun x hx => (h.diff _ (ht.trans hx.1.le)).differentiableWithinAt)
  have hclose : |t - (p : ℝ)| ≤ (L : ℝ) :=
    abs_le.mpr ⟨by linarith [htp.1], by linarith [htp.2]⟩
  have ht' := h.real_window he hp hq (t := t) (by linarith)
  refine ⟨t, Ioo_subset_Icc_self htp, ?_, ht', ?_⟩
  · rw [hd, add_sub_cancel_left, div_one]
    simpa [sample] using hq (p + 1) (by omega) (by omega)
  · intro u hu
    have hu' := h.real_window he hp hq (t := u)
      (by linarith only [hu, hclose, abs_sub_le u t (p : ℝ)])
    rw [abs_sub_comm (M t)] at ht'
    linarith only [abs_sub_le (M u) (M p) (M t), hu', ht']

end Table

/-- Tail estimates for a sequence of tables. Thresholds, window radii and
one-step losses may depend on the table. -/
structure PotentialControl (M : ℕ → ℝ → ℝ) (T L : ℕ → ℕ) (e : ℕ → ℝ) : Prop where
  slope : ∀ᶠ k in atTop, SlopeControl (M k) (T k) (e k)
  nonneg : ∀ᶠ k in atTop, 0 ≤ e k
  pos : ∀ᶠ k in atTop, 0 < L k
  small : Tendsto (fun k => (L k : ℝ) * e k) atTop (𝓝 0)

/-- Real-time observations along a sequence of tables, with vanishing
derivatives and uniformly small variation on the prescribed windows. -/
structure QuietSequence (M : ℕ → ℝ → ℝ) (T L k : ℕ → ℕ) (t : ℕ → ℝ) : Prop where
  time : Tendsto t atTop atTop
  late : ∀ᶠ j in atTop, (T (k j) : ℝ) + 2 * L (k j) ≤ t j
  small : Tendsto (fun j => deriv (M (k j)) (t j)) atTop (𝓝 0)
  flat : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ u : ℝ,
    |u - t j| ≤ (L (k j) : ℝ) → |M (k j) u - M (k j) (t j)| < ε

variable {M : ℕ → ℝ → ℝ} {T L : ℕ → ℕ} {e : ℕ → ℝ}

/-- Diverging changes of index preserve the small-window conditions. -/
theorem QuietSequence.comp {k s : ℕ → ℕ} {t : ℕ → ℝ}
    (h : QuietSequence M T L k t) (hs : Tendsto s atTop atTop) :
    QuietSequence M T L (k ∘ s) (t ∘ s) :=
  ⟨h.time.comp hs, hs.eventually h.late, h.small.comp hs,
    fun ε hε => hs.eventually (h.flat ε hε)⟩

/-- Single-step losses vanish because every radius is eventually at least one. -/
theorem PotentialControl.tendsto_loss (h : PotentialControl M T L e) :
    Tendsto e atTop (𝓝 0) := by
  apply squeeze_zero' h.nonneg _ h.small
  filter_upwards [h.nonneg, h.pos] with k hk hl
  exact le_mul_of_one_le_left hk (by exact_mod_cast hl)

/-- Move each sampled center forward by at most one unit. Both the value
and the limiting state can then be compared to those at integer times. -/
theorem PotentialControl.select_times (h : PotentialControl M T L e) {p : ℕ → ℕ}
    (hp : Tendsto p atTop atTop)
    (hw : ∀ᶠ k in atTop, T k + 2 * L k ≤ p k ∧
      Quiet (sample (M k)) (p k) (2 * L k) (6 * (L k : ℝ) * e k)) :
    ∃ t : ℕ → ℝ, (∀ᶠ k in atTop, (p k : ℝ) ≤ t k ∧ t k ≤ (p k : ℝ) + 1) ∧
      QuietSequence M T L id t ∧
      Tendsto (fun k => dist (M k (t k)) (M k (p k))) atTop (𝓝 0) := by
  have hsel : ∀ᶠ k in atTop, ∃ t ∈ Icc (p k : ℝ) (p k + 1),
      |deriv (M k) t| ≤ 6 * (L k : ℝ) * e k ∧
      |M k t - M k (p k)| ≤ 10 * (L k : ℝ) * e k ∧
      ∀ u : ℝ, |u - t| ≤ (L k : ℝ) → |M k u - M k t| ≤ 20 * (L k : ℝ) * e k := by
    filter_upwards [h.slope, h.nonneg, h.pos, hw] with k hs he hl hwin
    exact hs.select_time he hl hwin.1 hwin.2
  obtain ⟨N, hN⟩ := eventually_atTop.mp hsel
  choose! t ht using hN
  have hnear : ∀ᶠ k in atTop, (p k : ℝ) ≤ t k ∧ t k ≤ (p k : ℝ) + 1 :=
    eventually_atTop.mpr ⟨N, fun k hk => (ht k hk).1⟩
  have hzero (c : ℝ) : Tendsto (fun k => c * (L k : ℝ) * e k) atTop (𝓝 0) := by
    simpa only [mul_zero, mul_assoc] using h.small.const_mul c
  refine ⟨t, hnear, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · exact tendsto_atTop_mono' _ (hnear.mono fun _ hk => hk.1)
      (tendsto_natCast_atTop_atTop.comp hp)
  · filter_upwards [hw, hnear] with k hk ht'
    exact le_trans (by exact_mod_cast hk.1) ht'.1
  · apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ (hzero 6)
    filter_upwards [eventually_ge_atTop N] with k hk
    simpa only [Real.norm_eq_abs, id_eq] using (ht k hk).2.1
  · intro ε hε
    filter_upwards [eventually_ge_atTop N, (hzero 20).eventually (gt_mem_nhds hε)] with k hk hlt
    exact fun u hu => lt_of_le_of_lt ((ht k hk).2.2.2 u hu) hlt
  · apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ (hzero 10)
    filter_upwards [eventually_ge_atTop N] with k hk
    simpa only [Real.dist_eq] using (ht k hk).2.2.1

end UniqueCFT.Selection
end
