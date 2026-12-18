module

public import StressTensor.Mirror.Block
public import StressTensor.Kernel.Lift
public import UniqueCFT.Lattice.Transfer.Cylinder

/-!
# Symmetry in weak limits of moving spin records

The Hermite coupling need not commute with any lattice symmetry. Testing
with moving bounded cylinders and returning to the original spin law
suffices to pass each character to the limiting magnetic space.
-/

@[expose] public section
noncomputable section
namespace StressTensor.Mirror

open Filter MeasureTheory QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT.Transfer UniqueCFT.Coupling UniqueCFT.Mixing
open UniqueCFT.Entropy.Transfer (boundedSample boundedSample_ae)
open UniqueCFT.Entropy.Kosaki (inner_of_sample)
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {u : ℕ → Ambient ν} {x : Lp ℝ 2 μ.toMeasure} {k : Frame}
    {t : ℕ → ℝ}

/-- Pull back a spin observable to the common realization, without
selecting a representative of the L² class. -/
abbrev lifted (r : Realization ν p a μ) (j : ℕ) :=
  Kernel.lift r j

abbrev WeakReading (r : Realization ν p a μ) (u : ℕ → Ambient ν)
    (x : Lp ℝ 2 μ.toMeasure) :=
  Kernel.Weak (bulkMap μ) (fun j => lifted r j (u j)) x

variable (r : Realization ν p a μ)

theorem weak_test {S : ℕ → Finset Site} {F : ℕ → SpinConfiguration → ℝ}
    (h : WeakReading r u x) (hb : ∀ j, ‖u j‖ ≤ 1)
    (hl : ∀ j, SpinLocal (S j) (F j)) (hu : ∀ j, u j =ᵐ[ν.val.toMeasure] F j)
    (f : BoundedContinuousFunction TemperedField ℝ) {v : Lp ℝ 2 μ.toMeasure}
    (hv : v =ᵐ[μ.toMeasure] ⇑f) :
    Tendsto (fun j => ∫ σ, f (normalizedMagnetization ν p (a j) σ) * F j σ ∂ν.val.toMeasure)
      atTop (𝓝 ⟪v, x⟫) := by
  have hbound (j : ℕ) : ‖lifted r j (u j)‖ ≤ 1 := ((lifted r j).norm_map _).trans_le (hb j)
  refine (h.moving hbound (r.sample_limit f hv)).congr fun j => ?_
  have he : lifted r j (u j) =ᵐ[law μ] fun ω => F j (r.spin j ω) := Kernel.lift_ae r j (hu j)
  exact inner_of_sample (r.measure j)
    (f.continuous.measurable.comp (normalized_measurable ν p (r.limit.1.1 j)))
    (Reads.measurable (hl j)) (boundedSample_ae (r.measurable_field j) f) he

/-- A scalar character passes to the limit, tested against every
L² function, including observations outside the input cube. -/
theorem weak_character (h : WeakReading r u x) (hb : ∀ j, ‖u j‖ ≤ 1)
    {S : ℕ → Finset Site} {F : ℕ → SpinConfiguration → ℝ}
    (hl : ∀ j, SpinLocal (S j) (F j)) (hu : ∀ j, u j =ᵐ[ν.val.toMeasure] F j)
    (g : SpinConfiguration → SpinConfiguration)
    (hg : ∀ {T : Finset Site} {G : SpinConfiguration → ℝ}, SpinLocal T G →
      (∫ σ, G (g σ) ∂ν.val.toMeasure) = ∫ σ, G σ ∂ν.val.toMeasure)
    (b : TemperedField → TemperedField) (hc : Continuous b)
    (hp : MeasurePreserving b μ.toMeasure μ.toMeasure)
    (U : Lp ℝ 2 μ.toMeasure →ₗᵢ[ℝ] Lp ℝ 2 μ.toMeasure)
    (hU : ∀ v, U v =ᵐ[μ.toMeasure] v ∘ b) (hi : ∀ v, U (U v) = v)
    (ha : ∀ j σ, normalizedMagnetization ν p (a j) (g σ) =
      b (normalizedMagnetization ν p (a j) σ))
    (c : ℝ) (hf : ∀ j σ, F j (g σ) = c * F j σ) :
    U x = c • x := by
  let D := {v : Lp ℝ 2 μ.toMeasure | ⟪v, x⟫ = c * ⟪U v, x⟫}
  have hd : IsClosed D := isClosed_eq (continuous_id.inner continuous_const)
    (continuous_const.mul (U.continuous.inner continuous_const))
  have hall (v : Lp ℝ 2 μ.toMeasure) : ⟪v, x⟫ = c * ⟪U v, x⟫ := by
    apply hd.closure_eq.subset
    refine Metric.mem_closure_iff.mpr fun ε hε => ?_
    obtain ⟨n, f, G, C, hcomp, hcont, hG, z, hz, hdist⟩ :=
      exists_cylinder_univ (μ := μ) v (half_pos hε)
    refine ⟨z, ?_, hdist.trans_lt (half_lt_self hε)⟩
    let q := boundedCylinder f hcont hG
    have hz' : z =ᵐ[μ.toMeasure] ⇑q := hz
    have hq : U z =ᵐ[μ.toMeasure] ⇑(q.compContinuous ⟨b, hc⟩) :=
      (hU z).trans (hp.quasiMeasurePreserving.ae_eq_comp hz')
    have h₁ := weak_test r h hb hl hu q hz'
    have h₂ := (weak_test r h hb hl hu _ hq).const_mul c
    change ⟪z, x⟫ = _
    refine tendsto_nhds_unique h₁ (h₂.congr fun j => ?_)
    obtain ⟨T, _, hT⟩ := cylinder_support ν p (r.limit.1.1 j) f
      (V := Set.univ) (fun i => ⟨hcomp i, Set.subset_univ _⟩) G
    have hlocal : SpinLocal T (fun σ => q (normalizedMagnetization ν p (a j) σ)) := hT
    have he := hg (hlocal.product (hl j))
    refine Eq.trans ?_ he
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall fun σ => by
      dsimp only
      rw [ha, hf, mul_left_comm]
      rfl
  apply ext_inner_left ℝ
  intro v
  rw [real_inner_smul_right, ← U.inner_map_map v (U x), hi, hall (U v), hi]

end StressTensor.Mirror
end
