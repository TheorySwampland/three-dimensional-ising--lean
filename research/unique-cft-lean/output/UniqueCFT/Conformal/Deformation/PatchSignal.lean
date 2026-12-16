module

public import UniqueCFT.Conformal.Deformation.Experiment
public import UniqueCFT.Conformal.Deformation.Cell

/-! The interior spin sums on an arbitrary finite free box represent
the physical patch profiles. Missing vertices have zero coefficients.
The ambient chart is retained by extending the physical dose by zero. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Deformation

open MeasureTheory Filter Metric QFTInfra.Foundation QFTModel.Ising3D Sampling Overlap

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {ν : CriticalState} {p : NormalizationTest} {S : Finset Site}
    {Δ M r : ℝ} {P : Grid M⁻¹} {z b c : Point 2}
    {φ dose : Point 2 → ℝ} {ρ : Measure (Point 2)} {T : Set (Point 2)}

/-- Representatives of the extended interior array. -/
theorem boxArray_patch_ae (D : Finset Site) {V : Set (Point 2)}
    (hT : MeasurableSet T) (hρ : ρ = volume.restrict T)
    (L : F →ₗᵢ[ℝ] Lp ℝ 2 (ρ.restrict V)) {v : ↥S → F}
    (hv : ∀ i : ↥S, ⇑(L (v i)) =ᵐ[ρ.restrict V] Spin.patchProfile ν p Δ P dose z b c φ i.val)
    (hc : ∀ x ∈ T, dose x ≠ 0 → P.site (patchMap z b c φ x) ∈ S) (i : ↥D) :
    ⇑(L (Spin.boxArray D v i)) =ᵐ[ρ.restrict V] Spin.patchProfile ν p Δ P dose z b c φ i.val := by
  by_cases hi : i.val ∈ S
  · simp only [Spin.boxArray, extendDirection, hi, ↓reduceDIte]
    exact hv ⟨i.val, hi⟩
  have ha : ∀ᵐ x ∂ρ, x ∈ T := hρ.symm ▸ ae_restrict_mem hT
  simp only [Spin.boxArray, extendDirection, hi, ↓reduceDIte, map_zero]
  filter_upwards [ae_restrict_of_ae ha, Lp.coeFn_zero (E := ℝ) (p := 2) (μ := ρ.restrict V)]
    with x hx hz
  refine hz.trans ?_
  by_cases hd : dose x = 0
  · simp [Spin.patchProfile, hd]
  have hj : P.site (patchMap z b c φ x) ≠ i.val := fun he => hi (he ▸ hc x hx hd)
  simp [Spin.patchProfile, hj]

def patchSignal (ν : CriticalState) (p : NormalizationTest) (Δ : ℝ) (P : Grid M⁻¹)
    (dose : Point 2 → ℝ) (z b c : Point 2) (φ : Point 2 → ℝ)
    {D : Finset Site} (σ : Spin.Pattern D) (x : Point 2) : ℝ :=
  ∑ i : ↥D, Spin.value i σ * Spin.patchProfile ν p Δ P dose z b c φ i.val x

theorem boxSignal_patch_ae (D : Finset Site) {V : Set (Point 2)}
    (hT : MeasurableSet T) (hρ : ρ = volume.restrict T)
    (L : F →ₗᵢ[ℝ] Lp ℝ 2 (ρ.restrict V)) {v : ↥S → F}
    (hv : ∀ i : ↥S, ⇑(L (v i)) =ᵐ[ρ.restrict V] Spin.patchProfile ν p Δ P dose z b c φ i.val)
    (hc : ∀ x ∈ T, dose x ≠ 0 → P.site (patchMap z b c φ x) ∈ S) (σ : Spin.Pattern D) :
    ⇑(L (Signal.linear (Spin.boxArray D v) Spin.value σ))
      =ᵐ[ρ.restrict V] patchSignal ν p Δ P dose z b c φ σ := by
  simp only [Signal.linear, map_sum, map_smul]
  let q (i : ↥D) := Spin.value i σ • L (Spin.boxArray D v i)
  have hall : ∀ᵐ x ∂ρ.restrict V, ∀ i : ↥D, q i x =
      Spin.value i σ * Spin.patchProfile ν p Δ P dose z b c φ i.val x := by
    refine ae_all_iff.mpr fun i => ?_
    filter_upwards [Lp.coeFn_smul (Spin.value i σ) (L (Spin.boxArray D v i)),
      boxArray_patch_ae D hT hρ L hv hc i] with x hx hy
    dsimp only [q]
    rw [hx, Pi.smul_apply, smul_eq_mul, hy]
  filter_upwards [Lp.coeFn_finsetSum Finset.univ q, hall] with x hx hy
  change (∑ i, q i) x = _
  rw [hx, Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => hy i

theorem patchSignal_scaled (ν : CriticalState) (p : NormalizationTest) (Δ : ℝ)
    (P : Grid M⁻¹) (dose : Point 2 → ℝ) (z b c x₀ : Point 2) (φ : Point 2 → ℝ)
    (T : Set (Point 2)) (hr : 0 < r) {D : Finset Site} (σ : Spin.Pattern D) (x : Point 2) :
    r ^ (3/2 : ℝ) * T.indicator (patchSignal ν p Δ P dose z b c φ σ) (x₀ + r • x) =
      ∑ i : ↥D, Spin.value i σ * Spin.cellProfile ν p Δ r P
        (amplitude r Δ (T.indicator dose) z b c x₀ φ)
        (fun y => patchMap z b c φ (x₀ + r • y)) i.val x := by
  have he (y : Point 2) : T.indicator (patchSignal ν p Δ P dose z b c φ σ) y =
      patchSignal ν p Δ P (T.indicator dose) z b c φ σ y := by
    by_cases hy : y ∈ T <;> simp [patchSignal, Spin.patchProfile, hy]
  rw [he, patchSignal, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_left_comm, Spin.patchProfile_scaled _ _ _ _ _ _ _ _ _ _ _ hr]

end UniqueCFT.Observation.Deformation
end
