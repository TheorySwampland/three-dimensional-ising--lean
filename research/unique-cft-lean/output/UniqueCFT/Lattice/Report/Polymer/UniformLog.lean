module

public import UniqueCFT.Lattice.Report.Polymer.Log
public import UniqueCFT.Lattice.Report.Polymer.Coordinates
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Uniform avoidance of the logarithmic branch cut, starting from
a lower bound at any sufficiently near real approximation. A stronger
polymer weight then turns all coordinate logarithms into a single
analytic map in the weaker weight. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Polymer

open QFTModel.Ising3D Set Filter Metric
open scoped Classical Topology

theorem UniformLog.lower {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (x : E)
    {δ m C : ℝ} (hd : 0 < δ) (hm : 0 < m) (hc : 0 < C) :
    ∃ η > (0:ℝ), η ≤ δ ∧ ∀ f : E → ℂ, AnalyticOnNhd ℂ f (ball x δ) →
      (∀ z ∈ ball x δ, ‖f z‖ ≤ C) → ∀ y ∈ ball x η, m ≤ (f y).re →
        ∀ z ∈ ball x η, m/2 ≤ (f z).re := by
  let η := min δ (m/4 / (2*C/δ))
  have he : 0 < η := by unfold η; positivity
  have hδ : η ≤ δ := min_le_left _ _
  have hη : 2*C/δ*η ≤ m/4 := (le_div_iff₀' (by positivity)).mp (min_le_right _ _)
  refine ⟨η,he,hδ,?_⟩
  intro f ha hb y hy hy' z hz
  have hu (u : E) (hh : u ∈ ball x η) : dist (f u) (f x) ≤ m/4 :=
    (Complex.dist_le_div_mul_dist_of_mapsTo_ball ha.differentiableOn
      (NormalFamily.image_ball hd hb) (ball_subset_ball hδ hh)).trans
      ((mul_le_mul_of_nonneg_left (mem_ball.mp hh).le (by positivity)).trans hη)
  have ht := (dist_triangle_right (f y) (f z) (f x)).trans (add_le_add (hu _ hy) (hu _ hz))
  rw [dist_eq_norm] at ht
  have hr := (Complex.re_le_norm (f y - f z)).trans ht
  rw [Complex.sub_re] at hr
  linarith only [hy',hr]

theorem Controlled.pack_log {A : Type} [Fintype A] {r s t δ C m : ℝ}
    [Fact (1 < r)] [Fact (1 < s)]
    (x : Space A r) (N : Space A r → (Site → A) → ℂ)
    (ho : ∀ a, AnalyticOnNhd ℂ (fun z => N z a) (ball x δ)) (hm : 0 < m)
    (hl : ∀ z ∈ ball x δ, ∀ a, m ≤ (N z a).re) (ht : s < t)
    (hc : ∀ z ∈ ball x δ, Controlled t (fun a => Complex.log (N z a)) C) :
    ∃ Q : Space A r → Space A s, AnalyticOnNhd ℂ Q (ball x δ) ∧
      ∀ z ∈ ball x δ, ‖Q z‖ ≤ C ∧ ∀ a, Space.read s a (Q z) = Complex.log (N z a) := by
  cases isEmpty_or_nonempty A with
  | inl he =>
    refine ⟨fun _ => 0,fun _ _ => analyticAt_const,fun z hz => ?_⟩
    rw [norm_zero]
    exact ⟨(hc z hz).nonneg (zero_le_one.trans ((Space.lower s).trans ht.le)),
      fun a => isEmptyElim (a 0)⟩
  | inr ha =>
    obtain ⟨a⟩ := ha
    let f (z : Space A r) (y : Site → A) := Complex.log (N z y)
    have hf (y) : AnalyticOnNhd ℂ (fun z => f z y) (ball x δ) :=
      fun z hz => (ho y z hz).clog (Complex.mem_slitPlane_iff.mpr
        (Or.inl (hm.trans_le (hl z hz y))))
    refine ⟨fun z => Space.pack s (f z),Space.pack_analytic a ht isOpen_ball hf hc,?_⟩
    intro z hz
    have hh := (hc z hz).smaller (zero_le_one.trans (Space.lower s)) ht.le
    have hr (y) : Space.read s y (Space.pack s (f z)) = f z y := Space.read_pack hh y
    refine ⟨?_,hr⟩
    apply (Space.controlled _ _).mp
    simp_rw [hr]
    exact hh

end UniqueCFT.Report.Polymer
end
