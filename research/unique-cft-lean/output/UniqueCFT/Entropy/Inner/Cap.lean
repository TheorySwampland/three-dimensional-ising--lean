module

public import UniqueCFT.Entropy.Inner.Ordered

/-! The exact history of the moving cap when a new spin is first
encountered. Open disks retain the strict order of the entrance times. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner

open MeasureTheory Set Filter Metric
open scoped Topology

variable {r u v : ℝ} {ω : Circle × ℂ} {z : ℂ} {i j : Site}

/-- The first horizontal displacement at which the moving cap reaches z. -/
def capTime (r : ℝ) (z : ℂ) : ℝ := z.re - chord r z.im

theorem continuous_capTime (r : ℝ) : Continuous (capTime r) :=
  Complex.continuous_re.sub ((continuous_chord r).comp Complex.continuous_im)

theorem mem_right_wing :
    z ∈ wing r 0 v ↔ |z.im| < r ∧ 0 ≤ capTime r z ∧ capTime r z < v := by
  rw [wing, Set.mem_sdiff, ← Complex.ofReal_zero, ← tube_singleton, mem_tube, mem_tube, capTime]
  constructor
  · rintro ⟨⟨hy, hx, hv⟩, hn⟩
    have hh : ¬z.re < (0 : ℝ) + chord r z.im := fun h => hn ⟨hy, hx, h⟩
    exact ⟨hy, by linarith, by linarith⟩
  · rintro ⟨hy, hx, hv⟩
    have hc := chord_pos hy
    refine ⟨⟨hy, by linarith, by linarith⟩, ?_⟩
    rintro ⟨_, _, hh⟩
    linarith

theorem cap_center_norm (hz : |z.im| < r) : ‖z - (capTime r z : ℂ)‖ = r := by
  have hr := (abs_nonneg _).trans_lt hz
  have hh := sq_lt_sq' (abs_lt.mp hz).1 (abs_lt.mp hz).2
  apply (sq_eq_sq₀ (norm_nonneg _) hr.le).mp
  rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im, sub_zero, capTime, sub_sub_cancel, ← sq, ← sq,
    chord, Real.sq_sqrt (sub_nonneg.mpr hh.le)]
  ring

theorem ball_union_wing (r : ℝ) (hv : 0 ≤ v) :
    ball (0 : ℂ) r ∪ wing r 0 v = tube r 0 v := by
  have hs : ball (0 : ℂ) r ⊆ tube r 0 v := by
    simpa only [tube_singleton, Complex.ofReal_zero] using tube_mono (le_refl (0 : ℝ)) hv r
  exact Set.union_sdiff_cancel hs

/-- Entry clock on the sampled lattice. -/
def arrival (r : ℝ) (ω : Circle × ℂ) (i : Site) : ℝ :=
  capTime r (position ω i)

/-- All sites already observed at entry, including the initial disk. -/
def capHistory (r : ℝ) (ω : Circle × ℂ) (i : Site) : Finset Site :=
  sites ω (tube r 0 (arrival r ω i))

theorem entry_time (hi : i ∈ sites ω (wing r 0 v)) :
    |(position ω i).im| < r ∧ 0 ≤ arrival r ω i ∧ arrival r ω i < v :=
  mem_right_wing.mp ((mem_sites (window_wing _ _ _).bounded).mp hi)

theorem capHistory_eq (hi : i ∈ sites ω (wing r 0 v)) :
    capHistory r ω i =
      sites ω (ball 0 r) ∪ earlier (arrival r ω) (sites ω (wing r 0 v)) i := by
  obtain ⟨_, h₀, hv⟩ := entry_time hi
  rw [capHistory, ← ball_union_wing r h₀,
    sites_union isBounded_ball (window_wing _ _ _).bounded]
  congr 1
  ext j
  rw [earlier, Finset.mem_filter, mem_sites (window_wing _ _ _).bounded,
    mem_sites (window_wing _ _ _).bounded, mem_right_wing, mem_right_wing]
  unfold arrival at *
  exact ⟨fun ⟨hy, h, hl⟩ => ⟨⟨hy, h, hl.trans hv⟩, hl⟩,
    fun ⟨⟨hy, h, _⟩, hl⟩ => ⟨hy, h, hl⟩⟩

/-- The conditional contribution of each site is evaluated against the
actual swept tube, without replacing it by a tangent disk. -/
theorem cap_sum_eq (S : Finset Site → ℝ) (P : Finset Site)
    (hf : InjOn (arrival r ω) (sites ω (wing r 0 v))) :
    (∑ i ∈ sites ω (wing r 0 v), siteGain S P (capHistory r ω i) i) =
      cmi S P (sites ω (ball 0 r)) (sites ω (wing r 0 v)) :=
  ordered_history S P _ hf (fun _ => capHistory_eq)

theorem cap_sum_contact (S : Finset Site → ℝ) (u : ℝ)
    (hf : InjOn (arrival r ω) (sites ω (wing r 0 v))) :
    (∑ i ∈ sites ω (wing r 0 v),
      siteGain S (sites ω (wing r (-u) 0)) (capHistory r ω i) i) =
      sampleContact S r u v ω :=
  cap_sum_eq S _ hf

end UniqueCFT.Entropy.Sweep.Inner
end
