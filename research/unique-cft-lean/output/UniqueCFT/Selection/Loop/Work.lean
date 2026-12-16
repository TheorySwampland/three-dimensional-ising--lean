module

public import UniqueCFT.Selection.Loop.Payment
public import UniqueCFT.Selection.Loop.Budget

/-! All three discarded-tail work bounds follow from the quiet
endpoint dissipation estimate, including the change of label pair. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.AngularProbe

open MeasureTheory Filter Set UniqueCFT.Geometry Entropy Entropy.Sweep
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : AngularProfile} {Q : AngularProbe P Ω}
    {T k : ℕ → ℕ} {Z : ℕ → MotionPoint → ℝ} {A q c : ℝ} {t : ℕ → ℝ}
    {S : Finset Site → ℝ} {M : ℝ} {h : LoopData P S M}

private theorem dominated {μ : ℕ × ℕ → Measure Ω} {f g : ℕ × ℕ → Ω → ℝ}
    (hg : TestedNull iteratedTail μ g) (hm : ∀ ij, Measurable (f ij))
    (he : ∀ ij, ∀ᵐ z ∂μ ij, |f ij z| ≤ 24 * g ij z) :
    TestedNull iteratedTail μ f := by
  have hd : TestedNull iteratedTail μ (fun ij z => 24 * g ij z) := by
    refine ⟨hg.finite.mono fun _ hi => hi.const_mul 24, ?_⟩
    have ht := Tendsto.const_mul 24 hg.small
    simpa only [TestedError,integral_const_mul,mul_zero] using ht
  refine hd.of_bound ?_ (Eventually.of_forall he)
  exact hd.finite.mono fun ij hi => hi.mono' (hm _).aestronglyMeasurable
    ((he ij).mono fun _ hz => by rw [Real.norm_eq_abs]; exact hz)

theorem Endpoint.tail_cost (he : Q.Endpoint T Z k t) (hw : WorkControl P T A q c Z)
    (hl : Q.localRadii) (hs : Q.innerSupport) (h : LoopData P S M) (hz : WorkCover P S Z) :
    TestedNull iteratedTail (Q.law t) (fun ij z => (Q.baseline h t ij z).pos.cost) ∧
    TestedNull iteratedTail (Q.law t) (fun ij z => (Q.baseline h t ij z).neg.cost) ∧
    TestedNull iteratedTail (Q.law t) (fun ij z => (Q.baseline h t ij z).exit.cost) := by
  have hi := he.inner_work hw hs
  have ho : TestedNull iteratedTail (Q.law t)
      (fun ij z => Z ij.1 (motionProjection Q.β z)) := ⟨he.integrable,he.work⟩
  have hm := Q.measurable_cost h t
  have hb := payment_bound h hl hz t
  exact ⟨dominated hi (fun ij => (hm ij).1) (fun ij => (hb ij).mono fun _ h => h.1),
    dominated hi (fun ij => (hm ij).2.1) (fun ij => (hb ij).mono fun _ h => h.2.1),
    dominated ho (fun ij => (hm ij).2.2) (fun ij => (hb ij).mono fun _ h => h.2.2)⟩

/-- Two remaining isolated one-wing measurements for a reference. -/
structure IsolatedLimit (Q : AngularProbe P Ω) (t : ℕ → ℝ)
    (s : ℕ × ℕ → Sample Ω → SineReference) : Prop where
  wedge : TestedNull iteratedTail (Q.law t) (fun ij z => (s ij z).wedge)
  sweep : TestedNull iteratedTail (Q.law t) (fun ij z => (s ij z).sweep)

theorem Endpoint.local_limit (he : Q.Endpoint T Z k t) (hw : WorkControl P T A q c Z)
    (hl : Q.localRadii) (hs : Q.innerSupport) (hz : WorkCover P S Z) (hd : ExteriorDecay S)
    (hp : Q.IsolatedLimit t (fun ij z => (Q.baseline h t ij z).pos))
    (hn : Q.IsolatedLimit t (fun ij z => (Q.baseline h t ij z).neg))
    (hx : Q.IsolatedLimit t (fun ij z => (Q.baseline h t ij z).exit))
    (hu : PolynomialBudget P (Q.law t) (Q.upperPrice S t))
    {K : ℝ} (hk : 1 ≤ K)
    (hr : ∀ d ∈ ({K, 2*K} : Set ℝ), ∀ a : RepairAperture P,
      a.angle =ᶠ[atTop] (fun i => d * P.scale i) →
      PolynomialBudget P (Q.law t) (Q.repairPrice h a t)) :
    Q.LocalLimit h t := by
  obtain ⟨h₁,h₂,h₃⟩ := he.tail_cost hw hl hs h hz
  exact local_of_budget hd ⟨hp.wedge,hp.sweep,h₁⟩ ⟨hn.wedge,hn.sweep,h₂⟩
    ⟨hx.wedge,hx.sweep,h₃⟩ hu hk hr

end UniqueCFT.Selection.AngularProbe
end
