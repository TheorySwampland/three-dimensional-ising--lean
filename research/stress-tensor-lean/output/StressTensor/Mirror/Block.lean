module

public import StressTensor.Mirror.ShellRatio
public import StressTensor.Mirror.Character
public import StressTensor.Mirror.Compact

/-!
# Transfer of a limiting common line to the lattice

The compactness test uses normalized readings of the one-layer shells.
The conclusion applies simultaneously to all input readings in the closed
inner cube, with errors uniform in their supports and initial radii.
-/

@[expose] public section
noncomputable section
namespace StressTensor.Mirror

open Filter MeasureTheory QFTModel.Ising3D UniqueCFT.Mixing
open NormedSpace (normalize norm_normalize)

variable {ν : CriticalState} {k : Frame} {S U : Finset Site} {A Z : SpinConfiguration → ℝ}
    {t B α β M ε : ℝ} {u v : Ambient ν}

/-- A representative in the double-mirror sector, supported on the
outside record itself. -/
def OnRim (ν : CriticalState) (k : Frame) (t : ℝ) (u : Ambient ν) : Prop :=
  ∃ F : SpinConfiguration → ℝ, SpinLocal (rim t) F ∧ Character k F ∧ u =ᵐ[ν.val.toMeasure] F

def unitRim (ν : CriticalState) (k : Frame) (t : ℝ) : Set (Ambient ν) :=
  {u | OnRim ν k t u ∧ ‖u‖ ≤ 1}

theorem OnRim.smul (h : OnRim ν k t u) (c : ℝ) : OnRim ν k t (c • u) := by
  obtain ⟨F, hf, he, hu⟩ := h
  refine ⟨fun σ => c * F σ, fun _ _ hh => congrArg (c * ·) (hf _ _ hh), he.smul c, ?_⟩
  filter_upwards [Lp.coeFn_smul c u, hu] with σ hc heq
  rw [hc, Pi.smul_apply, heq, smul_eq_mul]

theorem OnRim.sub (h : OnRim ν k t u) (g : OnRim ν k t v) : OnRim ν k t (u-v) := by
  obtain ⟨F, hf, he, hu⟩ := h
  obtain ⟨G, hg, he', hv⟩ := g
  refine ⟨_, hf.sub hg, he.sub he', ?_⟩
  filter_upwards [Lp.coeFn_sub u v, hu, hv] with σ hs h₁ h₂
  rw [hs, Pi.sub_apply, h₁, h₂]

theorem OnRim.normalized (h : OnRim ν k t u) : normalize u ∈ unitRim ν k t := by
  refine ⟨h.smul _, ?_⟩
  by_cases hu : u = 0
  · simp [hu]
  exact (norm_normalize hu).le

theorem forecast_on_rim (ν : CriticalState) (t : ℝ) (hA : SpinLocal S A)
    (hk : Character k A) : OnRim ν k t (forecast ν hA t) :=
  ⟨_, recordPrediction_local _ _ _ _, hk.predict ν t hA, Q_ae ν t hA⟩

theorem BlockFit.lattice
    (hf : BlockFit (unitRim ν k t) (Q ν (B*t)) α β)
    (hB : 1 < B) (ht : 0 < t)
    (hA : SpinLocal S A) (hZ : SpinLocal U Z) (hAk : Character k A) (hZk : Character k Z)
    (hx : Inside t S) (hz : Inside t U)
    (hy : 0 < ‖forecast ν hZ t‖) (hret : α * ‖forecast ν hZ t‖ ≤ ‖forecast ν hZ (B*t)‖)
    (c : ℝ) : ∃ d : ℝ, ‖forecast ν hA (B*t) - d • forecast ν hZ (B*t)‖ ≤
      β * ‖forecast ν hA t - c • forecast ν hZ t‖ := by
  have hbt : t ≤ B*t := le_mul_of_one_le_left ht.le hB.le
  have hy' := forecast_on_rim ν t hZ hZk
  have hu := (forecast_on_rim ν t hA hAk).sub (hy'.smul c)
  have hr : α * ‖forecast ν hZ t‖ ≤ ‖Q ν (B*t) (forecast ν hZ t)‖ := by
    rwa [forecast, Q_tower ν hZ hz hbt]
  obtain ⟨d, hd⟩ := hf.residual hu.normalized hy'.normalized hy hr
  refine ⟨c+d, ?_⟩
  simp only [forecast, map_sub, map_smul, Q_tower ν hA hx hbt, Q_tower ν hZ hz hbt] at hd
  rw [add_smul, ← sub_sub]
  exact hd

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- The compactness input for the actual lattice. Only the fixed ratio B
is tested. -/
abbrev CompactLine (ν : CriticalState) (k : Frame) (B : ℝ)
    (H : Type*) [NormedAddCommGroup H] [NormedSpace ℝ H] (M ε : ℝ) :=
  PairLimit (unitRim ν k) (fun t => Q ν (B*t)) H M ε

/-- For all large starting radii and all readings A one coefficient works
at every outer radius. The pair-compactness input is qualitative. -/
theorem projection_of_compact {p : ℝ}
    (h : CompactLine ν k B H M ε) (hB : 1 < B) (hp : 0 ≤ p)
    (he : 0 ≤ ε) (ha : ε < α) (hrate : fitRate M α ε < blockRate B p)
    (hgap : blockRate B p < α) (hZ : SpinLocal U Z) (hZk : Character k Z)
    (hz : ∀ᶠ t : ℝ in atTop, 0 < ‖forecast ν hZ t‖ ∧
      α * ‖forecast ν hZ t‖ ≤ ‖forecast ν hZ (B*t)‖) :
    ∀ᶠ r : ℝ in atTop, Inside r U →
      ∀ (S : Finset Site) (A : SpinConfiguration → ℝ) (hA : SpinLocal S A),
        Character k A → Inside r S →
        ∃ c : ℝ, |c| ≤ tailFactor α (blockRate B p) * ‖reading ν hA‖ / ‖forecast ν hZ r‖ ∧
          ∀ t : ℝ, r ≤ t → ‖forecast ν hA t - c • forecast ν hZ t‖ ≤
            powerFactor B α p * (r / t) ^ p * ‖reading ν hA‖ := by
  obtain ⟨R, hR⟩ := eventually_atTop.1 (hz.and (h.eventually_fit he ha hrate))
  filter_upwards [eventually_ge_atTop R, eventually_gt_atTop (0:ℝ)] with r hrr hr
  intro hzr S A hA hk hx
  refine shell_fixed hA hZ hr hx hzr hB hp hgap (hR r hrr).1.1
    (fun t ht => (hR t (hrr.trans ht)).1.2) ?_
  intro t ht
  obtain ⟨⟨htp, htret⟩, hf⟩ := hR t (hrr.trans ht)
  exact hf.lattice hB (hr.trans_le ht) hA hZ hk hZk (hx.mono ht) (hzr.mono ht) htp htret

end StressTensor.Mirror
end
