module

public import UniqueCFT.Analysis.Rigidity.Tangential

/-! Returning the supporting plane to physical coordinates. This gives
a regular analytic patch of an arbitrary nonempty local zero set.
For a smaller observed set it supplies a patch of common zeros of all
its local analytic relations. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.AnalyticSupport

open Filter Set Metric
open scoped Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {A : Set E} (p : AnalyticSupport A)

def jac := Classical.choose p.regular

theorem read_derivative : HasStrictFDerivAt p.read (p.jac : E →L[ℝ] E) p.point := by
  rw [show (p.jac : E →L[ℝ] E) = fderiv ℝ p.read p.point from Classical.choose_spec p.regular]
  exact (p.analytic.contDiffAt (n := 1)).hasStrictFDerivAt_fderiv one_ne_zero

def lift := p.read_derivative.localInverse p.read p.jac p.point

theorem lift_zero : p.lift 0 = p.point := by
  rw [← p.zero]
  exact p.read_derivative.localInverse_apply_image

theorem lift_read : ∀ᶠ x in 𝓝 p.point, p.lift (p.read x) = x :=
  p.read_derivative.eventually_left_inverse

theorem read_lift : ∀ᶠ y in 𝓝 (0:E), p.read (p.lift y) = y := by
  rw [← p.zero]
  exact p.read_derivative.eventually_right_inverse

theorem analytic_lift : AnalyticAt ℝ p.lift 0 := by
  have h := p.read_derivative
  have ha := (h.toOpenPartialHomeomorph p.read).analyticAt_symm'
    h.mem_toOpenPartialHomeomorph_source p.analytic (i := p.jac) h.hasFDerivAt.fderiv
  change AnalyticAt ℝ p.lift (p.read p.point) at ha
  rwa [p.zero] at ha

theorem lift_derivative : HasStrictFDerivAt p.lift (p.jac.symm : E →L[ℝ] E) 0 := by
  rw [← p.zero]
  exact p.read_derivative.to_localInverse

theorem no_isolation (hh : ∃ᶠ x in 𝓝 p.point, x ∈ A ∧ x ≠ p.point) : p.plane ≠ ⊥ := by
  intro h
  obtain ⟨x,⟨hx,hn⟩,hr,hq⟩ := (hh.and_eventually (p.lift_read.and p.contains)).exists
  have he := hq hx
  rw [h,Submodule.mem_bot] at he
  exact hn (by rw [← hr,he,p.lift_zero])

variable {p}

theorem Least.patch (hp : p.Least) {f : E → F} (hf : AnalyticAt ℝ f p.point)
    (hz : ∀ᶠ x in 𝓝 p.point, x ∈ A → f x = 0) :
    ∀ᶠ y in 𝓝 (0:E), y ∈ p.plane → f (p.lift y) = 0 := by
  refine hp.propagate (hf.comp_of_eq p.analytic_lift p.lift_zero) ?_
  filter_upwards [p.lift_read,hz] with x hx h hx'
  rw [hx,h hx']

theorem Least.contains_zeros (hp : p.Least) {f : E → F} (hf : AnalyticAt ℝ f p.point)
    (hz : ∀ᶠ x in 𝓝 p.point, x ∈ A → f x = 0) :
    ∀ᶠ x in 𝓝 p.point, p.read x ∈ p.plane → f x = 0 := by
  have ht : Tendsto p.read (𝓝 p.point) (𝓝 0) := by
    simpa only [p.zero] using p.analytic.continuousAt.tendsto
  filter_upwards [ht.eventually (hp.patch hf hz),p.lift_read] with x hx he hm
  simpa only [he] using hx hm

theorem Least.regular_patch (hp : p.Least) {f : E → F} (hf : AnalyticAt ℝ f p.point)
    (hz : ∀ᶠ x in 𝓝 p.point, x ∈ A ↔ f x = 0) :
    ∀ᶠ x in 𝓝 p.point, x ∈ A ↔ p.read x ∈ p.plane := by
  filter_upwards [p.contains,hz,hp.contains_zeros hf (hz.mono fun _ h => h.mp)] with x hx h he
  exact ⟨hx,fun hm => h.mpr (he hm)⟩

end UniqueCFT.Rigidity.AnalyticSupport
end
