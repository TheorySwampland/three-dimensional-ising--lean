module

public import UniqueCFT.Conformal.VariationTest
public import UniqueCFT.Conformal.Flow

/-! On a sufficiently small parameter interval, the inverse pullbacks
of a compactly supported test have common compact support and stay away
from the moving pole. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open QFTInfra.Foundation QFTModel.Ising3D Filter Metric Set
open scoped Topology ContDiff

/-- A joint neighborhood of a compact fiber contains a uniform parameter interval. -/
theorem eventually_on_compact_fiber {X : Type*} [TopologicalSpace X]
    {K : Set X} (hc : IsCompact K) {P : ℝ → X → Prop}
    (h : ∀ x ∈ K, ∀ᶠ z : ℝ × X in 𝓝 (0, x), P z.1 z.2) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x ∈ K, P t x := by
  let U := {z : ℝ × X | P z.1 z.2}
  have hu : ({0} : Set ℝ) ×ˢ K ⊆ interior U := by
    rintro ⟨t, x⟩ ⟨ht, hx⟩
    obtain rfl : t = 0 := ht
    exact mem_interior_iff_mem_nhds.mpr (h x hx)
  obtain ⟨A, B, hA, _, h₀, hK, hab⟩ :=
    generalized_tube_lemma isCompact_singleton hc isOpen_interior hu
  filter_upwards [hA.mem_nhds (h₀ (mem_singleton 0))] with t ht
  exact fun x hx => interior_subset (hab (show (t, x) ∈ A ×ˢ B from ⟨ht, hK hx⟩))

/-- Joint smoothness of the special map on the open domain of the denominator. -/
theorem contDiffAt_special_parameter (e : Point 2) {z : ℝ × Point 2}
    (hp : 0 < specialDenom (z.1 • e) z.2) :
    ContDiffAt ℝ ∞ (fun p : ℝ × Point 2 => specialMap (p.1 • e) p.2) z := by
  have hd : ContDiffAt ℝ ∞ (fun p : ℝ × Point 2 => specialDenom (p.1 • e) p.2) z := by
    unfold specialDenom sqLength dotProduct
    fun_prop
  unfold specialMap
  exact (hd.inv hp.ne').smul (by unfold sqLength dotProduct; fun_prop)

/-- The weighted test is jointly smooth close to each regular point of the inverse. -/
theorem contDiffAt_timePullbackValue (Δ : ℝ) (f : RealTest) {z : ℝ × Point 2}
    (hp : 0 < specialDenom ((-z.1) • Pi.single 0 (1 : ℝ)) z.2) :
    ContDiffAt ℝ ∞ (fun p : ℝ × Point 2 => timePullbackValue Δ f p.1 p.2) z := by
  let e : Point 2 := -Pi.single 0 (1 : ℝ)
  have hp' : 0 < specialDenom (z.1 • e) z.2 := by simpa [e] using hp
  have hd : ContDiffAt ℝ ∞ (fun p : ℝ × Point 2 => specialDenom (p.1 • e) p.2) z := by
    unfold specialDenom sqLength dotProduct
    fun_prop
  have hf := (f.smooth ⊤).contDiffAt.comp z (contDiffAt_special_parameter e hp')
  apply (hf.mul (hd.rpow_const_of_ne (p := Δ - 3) hp'.ne')).congr_of_eventuallyEq
  filter_upwards [hd.continuousAt.eventually (lt_mem_nhds hp')] with w hw
  change 0 < specialDenom (w.1 • e) w.2 at hw
  simp only [timePullbackValue, neg_smul, e, smul_neg, Function.comp_apply] at hw ⊢
  rw [ite_eq_left hw]

/-- The support of the moving test is contained in a fixed ball:
pulling a nonzero value back to the original compact set and applying
the inverse map places it in the image of that compact set. -/
theorem timePullbackValue_common_support (Δ : ℝ) {f : RealTest}
    (hc : HasCompactSupport (f : Point 2 → ℝ)) :
    ∃ R > (0 : ℝ), tsupport (f : Point 2 → ℝ) ⊆ ball 0 R ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), Function.support (timePullbackValue Δ f t) ⊆ ball 0 R ∧
        ∀ y ∈ closedBall (0 : Point 2) R, 0 < specialDenom ((-t) • Pi.single 0 (1 : ℝ)) y := by
  obtain ⟨R, hR, hsub⟩ := hc.isBounded.subset_ball_lt 0 0
  let e : Point 2 := Pi.single 0 (1 : ℝ)
  have hfor : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x ∈ tsupport (f : Point 2 → ℝ),
      specialMap (t • e) x ∈ ball (0 : Point 2) R := by
    apply eventually_on_compact_fiber hc
    intro x hx
    have hp : 0 < specialDenom ((0 : ℝ) • e) x := by simp [specialDenom, sqLength]
    have ha := (contDiffAt_special_parameter e (z := (0, x)) hp).continuousAt
    apply ha.eventually
    exact isOpen_ball.mem_nhds (by simpa [specialMap, specialDenom, sqLength] using hsub hx)
  have hinv : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ y ∈ closedBall (0 : Point 2) R,
      0 < specialDenom ((-t) • e) y := by
    apply eventually_on_compact_fiber (isCompact_closedBall _ _)
    intro y _
    have hd : Continuous (fun p : ℝ × Point 2 => specialDenom ((-p.1) • e) p.2) := by
      unfold specialDenom sqLength dotProduct
      fun_prop
    exact (hd.tendsto (0, y)).eventually (lt_mem_nhds (by simp [specialDenom, sqLength]))
  refine ⟨R, hR, hsub, ?_⟩
  filter_upwards [hfor, hinv] with t ht hu
  refine ⟨?_, hu⟩
  intro y hy
  have hh : 0 < specialDenom ((-t) • e) y := by
    by_contra hn
    exact hy (ite_eq_right hn)
  have hf : f (specialMap ((-t) • e) y) ≠ 0 := by
    intro hz
    apply hy
    change (if 0 < specialDenom ((-t) • e) y then _ else _) = 0
    rw [ite_eq_left hh, hz, zero_mul]
  have hi := specialMap_neg_specialMap hh
  rw [neg_smul, neg_neg] at hi
  have hb := ht _ (subset_tsupport (f : Point 2 → ℝ) hf)
  rw [neg_smul, hi] at hb
  exact hb

/-- For small parameters a global Schwartz representative exists and
agrees with the explicit transport at every point, including the pole. -/
theorem eventually_timePullback_apply (Δ : ℝ) {f : RealTest}
    (hc : HasCompactSupport (f : Point 2 → ℝ)) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ y, timePullback Δ f t y = timePullbackValue Δ f t y := by
  obtain ⟨R, _, _, hall⟩ := timePullbackValue_common_support Δ hc
  filter_upwards [hall] with t ht
  have hs := ht.1.trans (ball_subset_closedBall (x := (0 : Point 2)) (ε := R))
  have hf := HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _) hs
  have hd : ContDiff ℝ ∞ (timePullbackValue Δ f t) := by
    refine contDiff_iff_contDiffAt.mpr fun y => ?_
    by_cases hy : y ∈ closedBall (0 : Point 2) R
    · exact (contDiffAt_timePullbackValue Δ f (z := (t, y)) (ht.2 y hy)).comp y
        (contDiffAt_const.prodMk contDiffAt_id)
    · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hy] with x hx
      exact not_not.mp (fun hn => hx (hs hn))
  have h : ∃ v : RealTest, ∀ y, v y = timePullbackValue Δ f t y :=
    ⟨hf.toSchwartzMap hd, fun _ => rfl⟩
  simpa only [timePullback, dite_eq_left h] using h.choose_spec

end UniqueCFT
end
