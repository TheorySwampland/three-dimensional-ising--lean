module

public import UniqueCFT.Entropy.Loop.Rate

/-! Integrability in the physical radius for nested families of windows.
The entropy need not be monotone. Subtracting the maximal single-site
cost times the area gives a monotone function. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep

open MeasureTheory Set Real
open scoped Interval

variable {S : Finset Site → ℝ} {b a c : ℝ}

theorem nested_integrable (hb : SiteBound S b) {A : ℝ → Set ℂ}
    (hw : ∀ r ∈ uIcc a c, Window (A r)) (hm : MonotoneOn A (uIcc a c)) :
    IntervalIntegrable (fun r => average S (A r)) volume a c := by
  have hv : MonotoneOn (fun r => volume.real (A r)) (uIcc a c) :=
    fun _ hx _ hy hxy => measureReal_mono (hm hx hy hxy) (hw _ hy).bounded.measure_lt_top.ne
  have hh : AntitoneOn (fun r => average S (A r) - volume.real (A r) * b) (uIcc a c) := by
    intro r hr s hs h
    linarith only [average_sub_le_of_subset hb (hw r hr) (hw s hs) (hm hr hs h)]
  have hi := (hh.intervalIntegrable (μ := volume)).add (hv.intervalIntegrable.mul_const b)
  simpa only [Pi.add_def, sub_add_cancel] using hi

/-- Radius changes in a tube retain every center and increase the disk
at each center. -/
theorem tube_radius_mono {L : ℝ} (hl : 0 ≤ L) : Monotone (fun r => tube r 0 L) := by
  intro r s hrs z hz
  obtain ⟨x, hx, hp⟩ := (mem_tube_iff_exists hl).mp hz
  exact (mem_tube_iff_exists hl).mpr ⟨x, hx, hp.trans_le hrs⟩

theorem StripEntropy.integrable_arm (h : StripEntropy S b)
    (ha : 0 < a) (hc : a ≤ c) {L : ℝ} (hl : 0 ≤ L) (t : ℝ) :
    IntervalIntegrable (fun r => excess S (exp t * r) (L * exp t)) volume a c := by
  have hr : Monotone (fun r => exp t * r) :=
    fun _ _ hxy => mul_le_mul_of_nonneg_left hxy (exp_pos _).le
  have hf : IntervalIntegrable (fun r => cost S (exp t * r) (L * exp t)) volume a c :=
    nested_integrable h.site (A := fun r => tube (exp t * r) 0 (L * exp t))
      (fun _ _ => window_tube _ _ _)
      (((tube_radius_mono (mul_nonneg hl (exp_pos t).le)).comp hr).monotoneOn _)
  have hg : IntervalIntegrable (fun r => diskCost S (exp t * r)) volume a c :=
    nested_integrable h.site (A := fun r => Metric.ball 0 (exp t * r))
      (fun _ _ => window_ball _ _)
      (fun _ _ _ _ hxy => Metric.ball_subset_ball (hr hxy))
  have hp : ∀ r ∈ uIcc a c, 0 < exp t * r := by
    rw [uIcc_of_le hc]
    exact fun _ h' => mul_pos (exp_pos _) (ha.trans_le h'.1)
  have hh : MonotoneOn (fun r => lineRate S (exp t * r)) (uIcc a c) := by
    intro r h₁ s h₂ hrs
    dsimp only
    rw [← stripRate_eq_lineRate h.submod h.translate h.nonneg h.site (hp r h₁).le,
      ← stripRate_eq_lineRate h.submod h.translate h.nonneg h.site (hp s h₂).le]
    exact h.monotone (mul_pos two_pos (hp r h₁)) (mul_pos two_pos (hp s h₂))
      (mul_le_mul_of_nonneg_left (hr hrs) two_pos.le)
  exact (hf.sub hg).sub (hh.intervalIntegrable.const_mul _)

end UniqueCFT.Entropy.Sweep
end
