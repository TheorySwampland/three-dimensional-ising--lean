module

public import StressTensor.IsingIII.RealTime.PointLimit.Form
public import StressTensor.IsingIII.RealTime.Average.Estimate

/-! Continuity in every energy graph for positive heat times and for a
time average between two moving heat operators. At a positive time, a fixed
part of the heat suffices to turn Hilbert convergence into graph convergence. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime.PointLimit

open Filter QFTInfra.WightmanAxiom UniqueCFT UniqueCFT.GNS.Spectrum
open scoped Topology ContDiff

variable {R : WightmanFamily 2} {ι : Type*} {l : Filter ι}
    {x₀ : GNS.space R} {x : ι → GNS.space R} {H : ℝ} {k : ℕ}

theorem heat_zero (hx : Smooth R x₀) (k : ℕ) :
    Tendsto (fun s : ℝ => graphNorm k ((timeHeat R).T s x₀ - x₀)) (𝓝[>] 0) (𝓝 0) := by
  refine graph_of_power hx ?_ (Band.heat_power_tendsto (spectrum R) hx k)
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
  exact smooth_heat (spectrum R) hs x₀

theorem heat_positive {u : ι → ℝ} (hH : 0 < H) (hu : Tendsto u l (𝓝 H))
    (ξ : GNS.space R) (k : ℕ) :
    Tendsto (fun i => graphNorm k ((timeHeat R).T (u i) ξ - (timeHeat R).T H ξ)) l (𝓝 0) := by
  have hp := half_pos hH
  have hh := half_lt_self hH
  have hs : ∀ᶠ i in l, H/2 < u i := hu.eventually (lt_mem_nhds hh)
  have hlim : Tendsto (fun i => (timeHeat R).T (u i - H/2) ξ) l
      (𝓝 ((timeHeat R).T (H - H/2) ξ)) :=
    tendsto_heat_apply (spectrum R) (sub_nonneg.mpr hh.le) (hu.sub_const _)
      (hs.mono fun _ hi => sub_nonneg.mpr hi.le) tendsto_const_nhds
  have hpow : Tendsto (fun i => (Band.shift (evolution R))^[k]
      ((timeHeat R).T (H/2) ((timeHeat R).T (u i - H/2) ξ))) l
      (𝓝 ((Band.shift (evolution R))^[k]
        ((timeHeat R).T (H/2) ((timeHeat R).T (H - H/2) ξ)))) :=
    ((Band.heat_power_continuous (spectrum R) hp k).tendsto _).comp hlim
  have he {t : ℝ} (ht : H/2 < t) :
      (timeHeat R).T (H/2) ((timeHeat R).T (t - H/2) ξ) = (timeHeat R).T t ξ := by
    rw [← (timeHeat R).add _ _ hp.le (sub_nonneg.mpr ht.le), add_sub_cancel]
  rw [he hh] at hpow
  refine graph_of_power (smooth_heat (spectrum R) hH ξ)
    (hs.mono fun i hi => smooth_heat (spectrum R) (hp.trans hi) ξ) (hpow.congr' ?_)
  filter_upwards [hs] with i hi
  rw [he hi]

theorem heat_sub (hH : 0 < H) (ξ : GNS.space R) (k : ℕ) :
    Tendsto (fun s : ℝ => graphNorm k ((timeHeat R).T (H-s) ξ - (timeHeat R).T H ξ))
      (𝓝[>] 0) (𝓝 0) := by
  refine heat_positive hH ?_ ξ k
  simpa only [sub_zero] using (show Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0)
    from nhdsWithin_le_nhds).const_sub H

/-- The output of a smooth time average varies continuously in the same graph. -/
theorem average (B : GNS.space R →L[ℂ] GNS.space R) {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hx₀ : Smooth R x₀) (hx : ∀ᶠ i in l, Smooth R (x i))
    (ht : Tendsto (fun i => graphNorm k (x i - x₀)) l (𝓝 0)) :
    Tendsto (fun i => graphNorm k (Average.op (evolution R) B hf.continuous hc (x i) -
      Average.op (evolution R) B hf.continuous hc x₀)) l (𝓝 0) := by
  have hb := ht.const_mul (Average.cost k f * ‖B‖)
  rw [mul_zero] at hb
  refine squeeze_zero' (Eventually.of_forall fun i => norm_nonneg _) ?_ hb
  filter_upwards [hx] with i hi
  rw [← map_sub]
  exact Average.graph_bound (evolution R) B (spectrum R) hf hc
    ((Schur.smoothDomain (evolution R)).sub_mem hi hx₀) k

theorem heat_apply {u : ι → ℝ} (hu : Tendsto u l (𝓝 0)) (hp : ∀ᶠ i in l, 0 < u i)
    (hx₀ : Smooth R x₀) (hx : ∀ᶠ i in l, Smooth R (x i))
    (ht : Tendsto (fun i => graphNorm k (x i - x₀)) l (𝓝 0)) :
    Tendsto (fun i => graphNorm k ((timeHeat R).T (u i) (x i) - x₀)) l (𝓝 0) :=
  graph_of_power hx₀ (hp.mono fun i hi => smooth_heat (spectrum R) hi (x i))
    (Band.heat_power_apply (spectrum R) hu (hp.mono fun _ hi => hi.le)
      hx k ((graph_iff_power hx₀ hx).mp ht))

/-- The left heat time tends to zero while the right heat time tends
to a positive value, with the total heat time held fixed. -/
theorem heat_average (B : GNS.space R →L[ℂ] GNS.space R) {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (hH : 0 < H)
    (ξ : GNS.space R) (k : ℕ) :
    Tendsto (fun s : ℝ => graphNorm k ((timeHeat R).T s
      (Average.op (evolution R) B hf.continuous hc ((timeHeat R).T (H-s) ξ)) -
      Average.op (evolution R) B hf.continuous hc ((timeHeat R).T H ξ)))
      (𝓝[>] 0) (𝓝 0) := by
  have hx : Smooth R ((timeHeat R).T H ξ) := smooth_heat (spectrum R) hH ξ
  have hs : ∀ᶠ s : ℝ in 𝓝[>] 0, Smooth R ((timeHeat R).T (H-s) ξ) := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hH)] with s hs
    exact smooth_heat (spectrum R) (sub_pos.mpr hs) ξ
  exact heat_apply (u := fun s : ℝ => s) nhdsWithin_le_nhds self_mem_nhdsWithin
    (Average.smooth (evolution R) B hf hc hx)
    (hs.mono fun _ hi => Average.smooth (evolution R) B hf hc hi)
    (average B hf hc hx hs (heat_sub hH ξ k))

end StressTensor.IsingIII.RealTime.PointLimit
end
