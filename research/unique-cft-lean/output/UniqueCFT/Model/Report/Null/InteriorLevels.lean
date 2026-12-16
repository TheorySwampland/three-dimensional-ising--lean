module

public import UniqueCFT.Model.Report.Null.InteriorExpansion
public import UniqueCFT.Model.Report.Null.FiniteOrder
public import UniqueCFT.Lattice.Report.Null.Resampling.RegularSpan

/-! At a physical fixed point the finite-order resampling estimate
follows from the actual level projections and the augmentation
filtration. The insertion and the exterior marks may vary jointly. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Lift
open _root_.UniqueCFT.Radial (level)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)
open Arc (Mark MeanContinuous Differential taper prod)
open Arc.Far
open scoped Classical TensorProduct

variable {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ} {μ : FieldLaw} {Δ : ℝ}
    {S : Protocol ν p} {R : ℝ} {K : Kernel S.menu.A}
    {n : ℕ} {hn : 0 < n} {j : S.menu.I} {w : Radial.Weight} {a : S.menu.A}
    [TopologicalSpace S.menu.A] [DiscreteTopology S.menu.A]
    [MeasurableSpace S.menu.A] [MeasurableSingletonClass S.menu.A]
    (hμ : IsSubsequentialScalingLimit ν p mesh μ) (hcf : IsConformalField μ Δ)
    (h : Fixed S j μ n hn Δ K) (hk : Local K R) (hr : R < 1/2)
    {A B H : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [CommRing B] [Algebra ℝ B] [FiniteDimensional ℝ B]
    [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    {B₀ : Base B} {q : B ⊗[ℝ] Radial.Space S.menu.A}
    {ι : Type*} [Fintype ι] {b : ℕ} {ℓ : Arc.Local B S.menu.A →ₗ[B] B}
    (L : ∀ e, Arc.Local B S.menu.A →ₗ[B] Mark B ↥(level hcf.1 e))
    (P : ∀ e, Mark B ↥(level hcf.1 e) →ₗ[B] Arc.Local B S.menu.A)

set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 850000 in
include h in
theorem interior_levels
    (he : Resampling.realPart B₀ q = encoded S μ K w a)
    (hp : ∀ e, B₀.Small 1 (L e - (radialRead hμ hcf hk hr a e).baseChange B))
    (hL : let _ := localTopology S.menu.A; ∀ e, ScalarRead (L e))
    (h₀ : ∀ e X, X ∈ Resampling.extended B₀ w a q → L e X = 0)
    (hlp : ∀ e v, L e (P e v) = v)
    (ho : ∀ e f, e ≠ f → (L e).comp (P f) = 0)
    (hℓ : MeanContinuous ℓ) (hz : ∀ X ∈ Resampling.extended B₀ w a q, ℓ X = 0)
    (hq : Resampling.RegularEnergy w a q) (l : B →ₗ[ℝ] ℝ)
    (D : Differential A B) (M : ι → Mark A H →ₗ[A] Arc.Local A S.menu.A)
    (T : ι → Module.End ℝ (Mark A H)) (v : ι → Mark A H) (V : Arc.Local B S.menu.A)
    (hb : 2 ≤ b) (i : ι) (C : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ Q : ℕ, ∀ N : ℕ, ∃ d s : ℕ, ∃ K : ℝ, 0 ≤ K ∧
      ∀ k r : ℕ, ∀ y : ι → Site, 1 ≤ δ * (b:ℝ)^k →
      (∀ t, (latticeRadius (y t):ℝ) ≤ C * (b:ℝ)^k) →
      (∀ t, t ≠ i → δ * (b:ℝ)^k ≤ (latticeRadius (y t-y i):ℝ)) →
      let u := fun t => ((T t)^k) (v t)
      let F := legs (fun t => D.lowerMap (M t)) (fun t => D.project.toLinearMap.rTensor _ (u t)) y
      let W := interior D (M i) (u i) V (taper hb r 0)
      ((b:ℝ)^k)^N *
        |l (ℓ (prod B S.menu.A (shiftA B S.menu.A (y i) W) (omitAt F i))) -
          ∑ e ∈ insert 3 (retainedLevels hμ hcf 0 d),
            l (ℓ (prod B S.menu.A (shiftA B S.menu.A (y i) (P e (L e W))) (omitAt F i)))| ≤
        K * ((b:ℝ)^k)^Q * ((b:ℝ)^r)^s := by
  exact interior_expansion hμ hcf L P hlp ho hL
    (finite_order hμ hcf h hk hr he hq.compatible L hp hL h₀)
    hℓ hz hq l D M T v V hb i C hδ

end UniqueCFT.Report.Null
end
