module

public import UniqueCFT.Entropy.Loop.CapPoint

/-! The actual pressure is bounded above by the root pressure of the
tangent disk. This uses inclusion in the conditioning set and lattice
strong subadditivity, without a comparison between continuum fields. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.ArcLoop

open Real Set Metric MeasureTheory Filter

variable {S : Finset Site → ℝ} {d r θ φ M : ℝ}

/-- The zero angle reads the inner disk contact, of opposite curvature. -/
theorem Gap.angular_inner (h : Gap d r) (S : Finset Site → ℝ) (θ : ℝ) :
    angular S d r θ 0 = pressure S d r (tracePoint d r θ (d-r)) := by
  rw [angular, sub_zero, h.cap_pi]

/-- The reflected angle reads the outer disk contact, of the same curvature. -/
theorem Gap.angular_outer (h : Gap d r) (S : Finset Site → ℝ) (θ : ℝ) :
    angular S d r θ π = pressure S d r (tracePoint d r θ (d+r)) := by
  rw [angular, sub_self, h.cap_zero]

theorem Gap.disk_subset (h : Gap d r) (hθ : θ ∈ Icc 0 (π/2)) (hφ : φ ∈ Icc 0 π) (a : Circle) :
    tangentSites a (Circle.exp (θ+φ)) r ⊆
      observed d r false a (tracePoint d r θ (capRadius d r φ)) := by
  intro i hi
  rw [mem_observed, h.cap_clock hθ, h.past_iff hθ]
  have hn : i ≠ 0 := by
    intro he
    rw [he] at hi
    exact zero_notMem_tangentSites _ _ _ hi
  refine ⟨hn, mem.mpr ⟨θ, ⟨hθ.1, le_rfl⟩, ?_⟩⟩
  rw [h.cap_point θ hφ, dist_eq_norm, add_assoc, add_sub_cancel_left, add_comm, orbit]
  exact (mem_tangentSites _ _ _ _).mp hi

theorem Gap.angular_le (h : Gap d r) (hs : Submodular S) (hm : SiteBound S M)
    (hθ : θ ∈ Icc 0 (π/2)) (hφ : φ ∈ Icc 0 π) :
    angular S d r θ φ ≤ rootMean S r := by
  have hv : π - φ ∈ Icc (0 : ℝ) π := ⟨sub_nonneg.mpr hφ.2, sub_le_self _ hφ.1⟩
  let z := tracePoint d r θ (capRadius d r (π-φ))
  have hp : Measurable (fun a : Circle => (a, z)) := measurable_id.prodMk measurable_const
  have hg : Measurable (fun a => score S d r false a z) := by
    simpa only [Function.comp_def, Function.uncurry] using (measurable_score S d r false).comp hp
  have hi : Integrable (fun a => score S d r false a z) orientation :=
    Integrable.of_bound hg.aestronglyMeasurable M (Eventually.of_forall fun _ =>
      by rw [Real.norm_eq_abs]; exact score_bound hm _ _ _ _ _)
  rw [← integral_root S r (Circle.exp (θ+(π-φ)))]
  apply integral_mono hi (integrable_root hm _ _)
  intro a
  exact hs.increment_antitone (h.disk_subset hθ hv a) (by
    rw [mem_observed]
    exact fun hh => hh.1 rfl)

theorem Gap.deficit (h : Gap d r) (hs : Submodular S) (hm : SiteBound S M)
    (hθ : θ ∈ Icc 0 (π/2)) (hφ : φ ∈ Icc 0 π) :
    0 ≤ rootMean S r - angular S d r θ φ ∧ rootMean S r - angular S d r θ φ ≤ 2 * M := by
  refine ⟨sub_nonneg.mpr (h.angular_le hs hm hθ hφ), ?_⟩
  linarith only [(abs_le.mp (rootMean_abs_le hm r)).2,
    (abs_le.mp (angular_bound hm d r θ φ)).1]

end UniqueCFT.Entropy.Sweep.ArcLoop
end
