module

public import UniqueCFT.Conformal.Radial.Spectrum
public import UniqueCFT.Conformal.Radial.Transfer
public import UniqueCFT.Conformal.Radial.Level

/-! A local reading on concentric spheres in unit coordinates. The
spectral cutoff keeps entire eigenspaces, including the threshold. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.EvenPair.Radial

open UniqueCFT.Radial UniqueCFT.CompactBound QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ h u L : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hs : IsScaleCovariant μ Δ) (hcf : IsConformalField μ Δ)

/-- Project a reading to the sphere of radius `r` centered at `X`, expressed
on the standard unit sphere. -/
def pack (X : Point 2) (r : ℝ) : Ambient μ →L[ℝ] Space μ :=
  (sphere μ).orthogonalProjectionOnto.comp (unplace hμ hs X r).toContinuousLinearMap

theorem pack_apply (X : Point 2) (r : ℝ) (f : Ambient μ) :
    pack hμ hs X r f = (sphere μ).orthogonalProjectionOnto (unplace hμ hs X r f) := rfl

theorem pack_bound (X : Point 2) (r : ℝ) (f : Ambient μ) :
    ‖pack hμ hs X r f‖ ≤ ‖f‖ :=
  ((sphere μ).norm_orthogonalProjectionOnto_apply_le _).trans_eq
    ((unplace hμ hs X r).norm_map f)

theorem place_pack (X : Point 2) (hu : 0 < u) (f : Ambient μ) :
    place hμ hs X u (pack hμ hs X u f).val = (sphereAt μ X u).starProjection f := by
  change place hμ hs X u ((sphere μ).starProjection (unplace hμ hs X u f)) = _
  rw [unplace_projection hμ hs X hu, place_unplace]

variable {X : Point 2} {f : Ambient μ}

theorem pack_transfer (hh : 0 < h) (hu : h ≤ u) (hf : f ∈ localSpace μ (insideAt X h)) :
    pack hμ hcf.1 X u f =
      S hcf.1 (-Real.log (h/u)) (pack hμ hcf.1 X h f) := by
  have hu' := hh.trans_le hu
  have hq := div_pos hh hu'
  have ht := neg_nonneg.mpr (Real.log_nonpos hq.le ((div_le_one hu').mpr hu))
  have he : unplace hμ hcf.1 X u f =
      move hcf.1 (-Real.log (h/u)) (unplace hμ hcf.1 X h f) := by
    apply (place hμ hcf.1 X u).injective
    rw [place_unplace, place_move hμ hcf.1 hu' hq, mul_div_cancel₀ h hu'.ne', place_unplace]
  rw [pack_apply, pack_apply, S_project hμ hcf ht (unplace_inside hμ hcf.1 hh hf), he]

/-- The orthogonal expansion up to and including a fixed energy. The
default threshold retains all one-site contributions through `2*Δ`. -/
structure Cutoff (hs : IsScaleCovariant μ Δ) (L : ℝ := 2 * Δ) where
  levels : Finset ℝ
  mem : ∀ d, d ∈ levels ↔ d ∈ exponents (S hs 1) L
  gap : ℝ
  positive : 0 < gap
  error : ∀ t : ℝ, 0 ≤ t → ∀ x : Space μ,
    ‖S hs t x - ∑ d ∈ levels, Real.exp (-t*d) • component hs d x‖ ≤
      Real.exp (-t*(L + gap)) * ‖x‖

theorem Cutoff.range {hs : IsScaleCovariant μ Δ} (D : Cutoff hs L)
    (d : ℝ) (hd : d ∈ D.levels) : 0 ≤ d ∧ d ≤ L :=
  ⟨((D.mem d).mp hd).1, ((D.mem d).mp hd).2.1⟩

include hμ hcf in
theorem exists_cutoff_at (L : ℝ) : Nonempty (Cutoff hcf.1 L) := by
  have hf := finite_levels hμ hcf
  obtain ⟨g,hg,hr⟩ := gap hf L
  refine ⟨⟨(hf L).toFinset, fun _ => (hf L).mem_toFinset, g, hg, ?_⟩⟩
  intro t ht x
  exact remainder (S_compact hμ hcf.1 one_pos)
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (S_selfAdjoint hμ hcf 1))
    (fun _ _ hx h => eigen_bounds hμ hcf hx h) ht
    (fun _ _ h => mode_of_one hμ hcf h t ht) (fun _ => (hf L).mem_toFinset) hr x

include hμ hcf in
theorem exists_cutoff : Nonempty (Cutoff hcf.1) :=
  exists_cutoff_at hμ hcf (2 * Δ)

theorem Cutoff.shell_error (D : Cutoff hcf.1 L) (hh : 0 < h) (hu : h ≤ u)
    (hf : f ∈ localSpace μ (insideAt X h)) :
    ‖pack hμ hcf.1 X u f -
        ∑ d ∈ D.levels, (h/u)^d • component hcf.1 d (pack hμ hcf.1 X h f)‖ ≤
      (h/u)^(L + D.gap) * ‖f‖ := by
  have hu' := hh.trans_le hu
  have hq := div_pos hh hu'
  have ht := neg_nonneg.mpr (Real.log_nonpos hq.le ((div_le_one hu').mpr hu))
  have he := D.error _ ht (pack hμ hcf.1 X h f)
  rw [pack_transfer hμ hcf hh hu hf]
  simp only [neg_neg, ← Real.rpow_def_of_pos hq] at he
  exact he.trans (mul_le_mul_of_nonneg_left (pack_bound hμ hcf.1 X h f)
    (Real.rpow_pos_of_pos hq _).le)

end StressTensor.IsingIII.EvenPair.Radial
end
