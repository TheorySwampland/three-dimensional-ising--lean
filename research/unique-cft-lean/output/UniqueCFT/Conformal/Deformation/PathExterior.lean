module

public import UniqueCFT.Conformal.Deformation.PathQuiet

/-! A free-box reduction for one step of a genuine spatial path. The
required agreement of the two models, the support of the even sampler
and the silence of the exterior observations follow from the geometry.
The extra exhaustion condition allows a second image for the input. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Deformation.SpatialPath

open Tiling (Space)
open Metric Set QFTInfra.Foundation QFTModel.Ising3D MeasureTheory Filter

variable {R Q w r B Δ C : ℝ} {b c z x₀ : Space} {φ ψ dose : Space → ℝ}
    {ν : CriticalState} {p : NormalizationTest} {ρ : Measure Space}
    {μ : FieldLaw} {f : RealTest} {s : Scale} {t : ℕ} {Extra : ℕ → ℕ → Prop}
    {G : Spin.AlignedGrid ν p μ Δ f s} (X : SpatialPath ρ G.sites)
    {I : ℕ → Type} (F : ∀ n, SpatialFamily ρ (I n)) [∀ n, Finite (I n)]

/-- The model and input may be read through different masks. The input
conditions on the choice of ambient boxes are deliberately independent
of the model geometry. -/
theorem step_of_patch (ht : t < X.count) (A : ∀ n, ↥(G.sites n) → (F n).span)
    (u : RegularStage Q z b c φ) (h : PatchStep R w B z b c x₀ φ ψ)
    (hQ : R ≤ Q) (hr : w ≤ r) (hd : ∀ᵐ x ∂ρ, dose x ≠ 0 → ‖x - z‖ ≤ Q)
    (hv : ∀ n i, X.profile t n i =ᵐ[ρ] Spin.patchProfile ν p Δ (G.sampler n) dose z b c φ i.val)
    (hv' : ∀ n i, X.profile (t + 1) n i =ᵐ[ρ]
      Spin.patchProfile ν p Δ (G.sampler n) dose z b c ψ i.val)
    (hExtra : ∀ n, ∀ᶠ m in atTop, Extra n m)
    (hb : ∀ m : ℕ → ℕ, (∀ n, Extra n (m n)) → (∀ n, G.sites n ⊆ box (m n)) →
      (∀ n, ∀ x ∈ patchImage w r x₀ 0 (patchMap z b c φ),
        Overlap.evenSite (r * G.m n) x ∈ box (m n)) →
      (∀ τ : ℝ, 0 < τ → ∀ᶠ n in atTop,
        Probe.Quiet (patchImage w r x₀ 0 (patchMap z b c φ)) τ (r * G.m n)
          (Spin.boxArray (box (m n)) (X.part F (ball x₀ (2 * w))ᶜ t n))) →
      let D := ball x₀ (2 * w)
      let e := fun n => boxExperiment (box (m n)) (X.part F Dᶜ t n) (X.input F Dᶜ A n)
        (X.part F D t n) (X.part F D (t+1) n) (X.input F D A n)
      LimL2Bound atTop (fun n => (e n).inputLaw)
        (fun n y => Real.log (Mixture.density (e n).p (e n).T y) -
          Real.log (Mixture.density (e n).p (e n).S y)) C) :
    (X.path F).Step atTop (fun n => Spin.mass ν (G.sites n))
      (fun n => Signal.linear (A n) Spin.value) t C := by
  let V := patchImage w r x₀ 0 (patchMap z b c φ)
  let Good (n m : ℕ) := Extra n m ∧
    (∀ i : Site, latticePoint (r * G.m n)⁻¹ i ∈ V → i ∈ box m) ∧
    (∀ x ∈ V, Overlap.evenSite (r * G.m n) x ∈ box m)
  have hg (n : ℕ) : ∀ᶠ m in atTop, Good n m := by
    have hm : 0 < r * G.m n := mul_pos (h.scale.width.trans_le hr) (by exact_mod_cast G.positive n)
    exact (hExtra n).and ((eventually_cover hm (h.image_bounded hr)).and
      (eventually_cover_even hm (h.image_bounded hr)))
  refine X.step_of_cut F (ball x₀ (2 * w)) measurableSet_ball ht A
    (X.patch_agrees G h hv hv') hg ?_
  intro m hm hs
  exact hb m (fun n => (hm n).1) hs (fun n => (hm n).2.2)
    (X.eventually_quiet F ht.le u h hQ hr hd hv
      (D := fun n => box (m n)) (Eventually.of_forall fun n => (hm n).2.1))

end UniqueCFT.Observation.Deformation.SpatialPath
end
