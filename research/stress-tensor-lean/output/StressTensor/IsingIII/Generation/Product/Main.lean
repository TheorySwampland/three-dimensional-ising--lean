module

public import StressTensor.IsingIII.Generation.Product.Regular
public import StressTensor.IsingIII.Generation.Product.Bounded

/-! The orthogonal projection acts on the entire natural graph of each
separated pair of plane magnetic readings. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Generation.Product

open Filter MeasureTheory UniqueCFT UniqueCFT.GNS.Spectrum
open UniqueCFT.Diamond.Domain.Magnetic
open UniqueCFT.Entropy.Planar
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology InnerProductSpace ComplexConjugate

attribute [local instance] Wick.plane_le

variable {ν : CriticalState} {μ : FieldLaw} {R : WightmanFamily 2}
    {p : NormalizationTest} {a : ℕ → ℝ}
    (M : RealTime.Unit.Model μ R p)
    (hμ : IsSubsequentialScalingLimit ν p a (Probe.law μ p))
    {u v : Plane.trials} {P : GNS.space R →L[ℂ] GNS.space R}

/-- Heat approximation in the graph for inputs with bounded plane
representatives. The output only needs to belong to L². -/
theorem on_bounded (hp : IsSelfAdjoint P) (hi : ∀ x, P (P x) = P x)
    (ht : ∀ t : ℝ, 0 < t → ∀ x, P ((timeHeat R).T t x) = (timeHeat R).T t (P x))
    (hs : EvenPair.Separated u v)
    (hf : EvenPair.FixesSeparated M hμ Plane.Profile.standard P)
    (hd : CommutantDense M hμ P u v)
    {x y : GNS.space R}
    (hx : ∃ D : ℝ, ∀ᵐ ω ∂(Probe.law μ p).toMeasure, ‖(M.identification hμ x).val ω‖ ≤ D)
    (hy : Rel M hμ u v x y) : Rel M hμ u v (P x) (P y) := by
  obtain ⟨D, hD⟩ := hx
  obtain ⟨t, _, hpos, ht₀⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have ht' : Tendsto t atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht₀, Eventually.of_forall hpos⟩
  let U := M.identification hμ
  let b (n : ℕ) := (timeHeat R).T (t n) x
  choose w hw hw' using fun n => on_heat M hμ hp hi ht hs hf hd (hpos n) x
  have hb : Tendsto b atTop (𝓝 x) := (timeHeat_tendsto R x).comp ht'
  have hU : Tendsto (fun n => (U (b n)).val) atTop (𝓝 (U x).val) :=
    tendsto_subtype_rng.mp ((U.continuous.tendsto x).comp hb)
  obtain ⟨s, hmono, hl⟩ := image_limit (g := fun n => (U (w n)).val) hU
    (multiplier_square M hμ u v) hD (fun n => heat_bounded M hμ hD (hpos n)) hy hw
  have hw₀ : Tendsto (fun n => U (w (s n))) atTop (𝓝 (U y)) :=
    tendsto_subtype_rng.mpr hl
  have hw₁ : Tendsto (fun n => w (s n)) atTop (𝓝 y) := by
    simpa only [Function.comp_def, LinearIsometryEquiv.symm_apply_apply] using
      (U.symm.continuous.tendsto (U y)).comp hw₀
  have hc : Continuous (fun a => (U (P a)).val) :=
    continuous_subtypeVal.comp (U.continuous.comp P.continuous)
  exact graph_closed ((hc.tendsto x).comp (hb.comp hmono.tendsto_atTop))
    ((hc.tendsto y).comp hw₁) (fun n => hw' (s n))

/-- The conclusion is a graph equality for the actual plane product,
before any bounded Borel transform is applied. -/
theorem graph (hp : IsSelfAdjoint P) (hi : ∀ x, P (P x) = P x)
    (ht : ∀ t : ℝ, 0 < t → ∀ x, P ((timeHeat R).T t x) = (timeHeat R).T t (P x))
    (hs : EvenPair.Separated u v)
    (hf : EvenPair.FixesSeparated M hμ Plane.Profile.standard P)
    (hd : CommutantDense M hμ P u v) :
    Multiplier.Graph ((M.identification hμ).conjStarAlgEquiv P) (multiplier hμ u v) := by
  apply graph_of_bounded
  intro x y hx hy
  obtain ⟨x, rfl⟩ := (M.identification hμ).surjective x
  obtain ⟨y, rfl⟩ := (M.identification hμ).surjective y
  simp only [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, LinearIsometryEquiv.symm_apply_apply]
  exact on_bounded M hμ hp hi ht hs hf hd hx hy

end StressTensor.IsingIII.Generation.Product
end
