module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.Convex

/-! Uniqueness and gluing of the logarithmic charts in the rotation audit, §3.3. -/

@[expose] public section
noncomputable section
namespace NonzeroQFT.SpectralWedge

open Filter Set
open scoped Topology

/-- Imaginary displacements measured in the norm dual to the spectral max norm. -/
def logDiamond (r : ℝ) : Set (ℂ × ℂ) := {z | |z.1.im| + |z.2.im| < r}

theorem isOpen_logDiamond (r : ℝ) : IsOpen (logDiamond r) :=
  isOpen_lt ((Complex.continuous_im.comp continuous_fst).abs.add
    (Complex.continuous_im.comp continuous_snd).abs) continuous_const

private theorem logDiamond_mono {a b : ℝ} (hab : a ≤ b) : logDiamond a ⊆ logDiamond b :=
  fun _ hz => lt_of_lt_of_le hz hab

private def horizontalStrip (r : ℝ) : Set ℂ := {z | |z.im| < r}

private theorem strip_eq (r : ℝ) :
    horizontalStrip r = Complex.im ⁻¹' Metric.ball (0 : ℝ) r := by
  ext z
  simp [horizontalStrip]

private theorem eqOn_strip_of_real {r : ℝ} (hr : 0 < r) {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (horizontalStrip r))
    (hg : DifferentiableOn ℂ g (horizontalStrip r)) (h : ∀ x : ℝ, f x = g x) :
    EqOn f g (horizontalStrip r) := by
  have hopen : IsOpen (horizontalStrip r) :=
    strip_eq r ▸ Metric.isOpen_ball.preimage Complex.continuous_im
  have hconv : Convex ℝ (horizontalStrip r) := strip_eq r ▸
    (convex_ball (0 : ℝ) r).linear_preimage Complex.imCLM.toLinearMap
  have hmap : MapsTo Complex.ofReal {(0 : ℝ)}ᶜ {(0 : ℂ)}ᶜ := by
    intro x hx
    simpa using hx
  have ht : Tendsto Complex.ofReal (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) :=
    Complex.continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin hmap
  apply (hf.analyticOnNhd hopen).eqOn_of_preconnected_of_frequently_eq
    (hg.analyticOnNhd hopen) hconv.isPreconnected (z₀ := 0)
  · simpa [horizontalStrip] using hr
  · exact ht.frequently (Frequently.of_forall h)

/-- Two holomorphic functions on a logarithmic diamond agreeing on the real plane
agree throughout. First continue along the first coordinate at real second coordinate,
then along the second coordinate in the remaining width. -/
theorem eqOn_logDiamond_of_real {r : ℝ} {f g : ℂ × ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (logDiamond r)) (hg : DifferentiableOn ℂ g (logDiamond r))
    (h : ∀ x y : ℝ, f (x, y) = g (x, y)) : EqOn f g (logDiamond r) := by
  intro z hz
  change |z.1.im| + |z.2.im| < r at hz
  have hx : |z.1.im| < r := by linarith [abs_nonneg z.2.im]
  have hfirst (y : ℝ) : f (z.1, y) = g (z.1, y) := by
    let e (w : ℂ) := (w, (y : ℂ))
    have he : Differentiable ℂ e := differentiable_id.prodMk (differentiable_const _)
    have hm : MapsTo e (horizontalStrip r) (logDiamond r) := by
      intro w hw
      simpa [e, horizontalStrip, logDiamond] using hw
    exact eqOn_strip_of_real (lt_of_le_of_lt (abs_nonneg _) hx)
      (hf.comp he.differentiableOn hm) (hg.comp he.differentiableOn hm) (fun x => h x y) hx
  let e (w : ℂ) := (z.1, w)
  have he : Differentiable ℂ e := (differentiable_const _).prodMk differentiable_id
  have hm : MapsTo e (horizontalStrip (r - |z.1.im|)) (logDiamond r) := by
    intro w hw
    change |w.im| < r - |z.1.im| at hw
    change |z.1.im| + |w.im| < r
    linarith
  exact eqOn_strip_of_real (sub_pos.mpr hx)
    (hf.comp he.differentiableOn hm) (hg.comp he.differentiableOn hm) hfirst
    (show |z.2.im| < r - |z.1.im| by linarith)

/-- A trace common to every narrower logarithmic diamond determines a holomorphic
function on the full open diamond, even if different damping constants were used. -/
theorem exists_logDiamond_of_subwidths (r : ℝ) (hr : 0 < r) (f : ℝ × ℝ → ℂ)
    (h : ∀ t, 0 < t → t < r → ∃ F : ℂ × ℂ → ℂ,
      DifferentiableOn ℂ F (logDiamond t) ∧ ∀ x y : ℝ, F (x, y) = f (x, y)) :
    ∃ F : ℂ × ℂ → ℂ, DifferentiableOn ℂ F (logDiamond r) ∧
      ∀ x y : ℝ, F (x, y) = f (x, y) := by
  classical
  choose F hF hreal using fun t : Ioo 0 r => h t t.property.1 t.property.2
  have hcover (z : ℂ × ℂ) (hz : z ∈ logDiamond r) :
      ∃ t : Ioo 0 r, z ∈ logDiamond t := by
    obtain ⟨t, hlt, htr⟩ := exists_between hz
    exact ⟨⟨t, lt_of_le_of_lt (add_nonneg (abs_nonneg _) (abs_nonneg _)) hlt, htr⟩, hlt⟩
  let G (z : ℂ × ℂ) := if hz : z ∈ logDiamond r then F (hcover z hz).choose z else 0
  have agree (t : Ioo 0 r) : EqOn G (F t) (logDiamond t) := by
    intro z hz
    have hzr : z ∈ logDiamond r := lt_trans hz t.property.2
    let u := (hcover z hzr).choose
    have hu : z ∈ logDiamond u := (hcover z hzr).choose_spec
    have hsmall : EqOn (F u) (F t) (logDiamond (min u.val t.val)) :=
      eqOn_logDiamond_of_real (r := min u.val t.val) ((hF u).mono (logDiamond_mono (min_le_left _ _)))
        ((hF t).mono (logDiamond_mono (min_le_right _ _)))
        (fun x y => (hreal u x y).trans (hreal t x y).symm)
    have hzt : z ∈ logDiamond (min u.val t.val) := by
      change |z.1.im| + |z.2.im| < min u.val t.val
      exact lt_min hu hz
    simpa only [G, dite_eq_left hzr] using hsmall hzt
  refine ⟨G, ?_, ?_⟩
  · intro z hz
    obtain ⟨t, ht⟩ := hcover z hz
    have hn := (isOpen_logDiamond t).mem_nhds ht
    exact (((hF t).differentiableAt hn).congr_of_eventuallyEq
      (eventuallyEq_of_mem hn (agree t))).differentiableWithinAt
  · intro x y
    let t : Ioo 0 r := ⟨r / 2, by constructor <;> linarith⟩
    have ht : ((x : ℂ), (y : ℂ)) ∈ logDiamond t := by
      simpa [logDiamond] using t.property.1
    exact (agree t ht).trans (hreal t x y)

/-- The positive-momentum wedge in (A12). -/
def momentumWedge (r : ℝ) : Set (ℂ × ℂ) :=
  {q | 0 < q.1.re ∧ 0 < q.2.re ∧ |q.1.arg| + |q.2.arg| < r}

/-- Principal logarithms transport the common logarithmic trace to the whole
positive-momentum wedge, including every smaller chart used in (A12). -/
theorem exists_momentumWedge_of_subwidths (r : ℝ) (hr : 0 < r) (f : ℝ × ℝ → ℂ)
    (h : ∀ t, 0 < t → t < r → ∃ F : ℂ × ℂ → ℂ,
      DifferentiableOn ℂ F (logDiamond t) ∧
        ∀ x y : ℝ, F (x, y) = f (Real.exp x, Real.exp y)) :
    ∃ G : ℂ × ℂ → ℂ, DifferentiableOn ℂ G (momentumWedge r) ∧
      ∀ x y : ℝ, 0 < x → 0 < y → G (x, y) = f (x, y) := by
  obtain ⟨F, hF, hreal⟩ := exists_logDiamond_of_subwidths r hr
    (fun p => f (Real.exp p.1, Real.exp p.2)) h
  let e (q : ℂ × ℂ) := (q.1.log, q.2.log)
  refine ⟨F ∘ e, hF.comp ?_ ?_, ?_⟩
  · intro q hq
    have hd : DifferentiableAt ℂ e q := ((Complex.differentiableAt_log (Complex.mem_slitPlane_iff.mpr (.inl hq.1))).comp q
      differentiableAt_fst).prodMk ((Complex.differentiableAt_log
        (Complex.mem_slitPlane_iff.mpr (.inl hq.2.1))).comp q differentiableAt_snd)
    exact hd.differentiableWithinAt
  · intro q hq
    simpa [e, logDiamond, Complex.log_im] using hq.2.2
  · intro x y hx hy
    simpa [Function.comp_def, e, ← Complex.ofReal_log hx.le, ← Complex.ofReal_log hy.le,
      Real.exp_log hx, Real.exp_log hy] using hreal (Real.log x) (Real.log y)

end NonzeroQFT.SpectralWedge
end
