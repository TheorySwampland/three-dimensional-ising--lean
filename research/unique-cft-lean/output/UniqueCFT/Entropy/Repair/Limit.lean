module

public import UniqueCFT.Entropy.Repair.Stability

/-! At a regular point of a supported graph the upper and lower
entropy comparisons see the same pressure. Vertical magnification
retains only an oriented interval of width equal to the graph speed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Repair

open Geometry Geometry.CapGraph Sweep Filter Set MeasureTheory
open scoped Topology

variable {S : Finset Site → ℝ} {M : ℝ} {g : CapGraph} {C : Set (ℂ × ℝ)}
  {F G : ℝ → Set ℂ} {z : ℂ} {p : ℝ → ℂ} {x w : ℝ}

theorem ae_stable (hc : g.Supported C) (hz : z ≠ 0) (he : ∀ q ∈ C, z ≠ q.1) :
    ∀ᵐ a ∂orientation, ∀ i : Site, i ≠ 0 → ∀ᶠ y in 𝓝 (z + rotation a (embed i)),
      y ∈ g.body ↔ z + rotation a (embed i) ∈ g.body := by
  have hh : ∀ᵐ a ∂orientation, ∀ q ∈ C, ∀ i : Site, i ≠ 0 →
      dist (z + rotation a (embed i)) q.1 ≠ q.2 :=
    (eventually_all_finite hc.finite).mpr fun q hq => ae_avoid_circle (he q hq)
  filter_upwards [hh, ae_avoid_circle (r := g.T) hz] with a ha hb
  intro i hi
  exact hc.stable (by simpa only [dist_zero_right] using hb i hi) (fun q hq => ha q hq i hi)

theorem Between.pressure_limit (f : Between g F) (hm : SiteBound S M) (hc : g.Supported C)
    (hz : z ≠ 0) (he : ∀ q ∈ C, z ≠ q.1) (hp : Tendsto p (𝓝[>] 0) (𝓝 z)) :
    Tendsto (fun h => pressure S (F h) (p h)) (𝓝[>] 0) (𝓝 (pressure S g.body z)) := by
  apply tendsto_integral_filter_of_dominated_convergence (μ := orientation)
    (F := fun h a => score S (F h) a (p h)) (f := fun a => score S g.body a z) (fun _ => M)
  · exact Eventually.of_forall fun h =>
      ((measurable_score S (f.window h)).comp (measurable_id.prodMk
        (measurable_const (a := p h)))).aestronglyMeasurable
  · exact Eventually.of_forall fun _ => Eventually.of_forall fun _ => by
      rw [Real.norm_eq_abs]
      exact score_bound hm _ _ _
  · exact integrable_const _
  filter_upwards [ae_stable hc hz he] with a ha
  exact tendsto_const_nhds.congr' ((f.environments hp a ha).mono
    fun _ hh => congrArg (increment S 0) hh.symm)

def pulse (S : Finset Site → ℝ) (g : CapGraph) (x w : ℝ) : ℝ :=
  (Iio (g.speed x)).indicator (fun _ => pressure S g.body (g.edge x)) w -
    (Iio 0).indicator (fun _ => pressure S g.body (g.edge x)) w

theorem gain_limit (f : Between g F) (q : Between g G) (hm : SiteBound S M)
    (hc : g.Supported C) (hx : |x| < g.T / 2) (he : ∀ c ∈ C, g.edge x ≠ c.1)
    (hd : DifferentiableAt ℝ g.height x) (hw : w ≠ g.speed x) :
    Tendsto (fun h => gain S g.body (g.moved h) (F h) (G h) (g.offset x w h))
      (𝓝[>] 0) (𝓝 (pulse S g x w)) := by
  have hz : g.edge x ≠ 0 := by
    intro hh
    have hi := (on_edge hx).2
    rw [hh, Complex.zero_im] at hi
    exact lt_irrefl _ hi
  have ht := crossing hx hd hw
  have hf := f.pressure_limit hm hc hz he (g.offset_limit x w)
  have hg := q.pressure_limit hm hc hz he (g.offset_limit x w)
  by_cases ha : w < 0 <;> by_cases hb : w < g.speed x
  · simp [pulse, ha, hb]
    apply tendsto_const_nhds.congr'
    filter_upwards [ht] with h hh
    simp [gain, hh.1, hh.2, ha, hb]
  · simp [pulse, ha, hb]
    apply hg.neg.congr'
    filter_upwards [ht] with h hh
    simp [gain, hh.1, hh.2, ha, hb]
  · simp [pulse, ha, hb]
    apply hf.congr'
    filter_upwards [ht] with h hh
    simp [gain, hh.1, hh.2, ha, hb]
  simp [pulse, ha, hb]
  apply tendsto_const_nhds.congr'
  filter_upwards [ht] with h hh
  simp [gain, hh.1, hh.2, ha, hb]

end UniqueCFT.Entropy.Repair
end
