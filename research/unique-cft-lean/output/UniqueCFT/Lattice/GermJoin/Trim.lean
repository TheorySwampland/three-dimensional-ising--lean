module

public import UniqueCFT.Lattice.Transfer.Band
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Trimming a thin neighborhood from the record

The smaller record may vary with the tolerance. The limiting test is
taken away from the trimming curve itself, which need not be contained
in the original region.
-/

@[expose] public section
noncomputable section

namespace UniqueCFT.Narrow.Germ

open MeasureTheory Filter Bornology Entropy Entropy.Kosaki Mixing Transfer
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)
open scoped Topology

variable {ν : CriticalState} {D : ℝ} {a δ : ℕ → ℝ}
    {Γ : Set ℂ} {S T : ℕ → Finset Site} {A : ℕ → ℕ → Finset Site}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {σ : ℕ → Ω → SpinConfiguration}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {J : E →ₗᵢ[ℝ] Lp ℝ 2 P}

/-- The discarded sites lie in a tube of shrinking physical width. -/
def ThinRetreat (a δ : ℕ → ℝ) (Γ : Set ℂ) (S : ℕ → Finset Site)
    (A : ℕ → ℕ → Finset Site) : Prop :=
  ∀ k, ∀ᶠ n in atTop, A k n ⊆ S n ∧
    ∀ x ∈ S n \ A k n, x 0 = 0 ∧ planePoint (a n) x ∈ Metric.thickening (δ k) Γ

theorem trim_close (ha : IsVanishingMesh a) (hδ : IsVanishingMesh δ)
    (hσ : ∀ n, MeasurePreserving (σ n) P ν.val.toMeasure)
    (hΓ : CurveCover Γ) (hA : ThinRetreat a δ Γ S A)
    (hD : 0 < D)
    (hT : ∀ᶠ n in atTop, ∀ y ∈ T n, ∀ z ∈ Γ, D ≤ dist (latticePoint (a n) y) (lift z))
    {G : ℕ → SpinConfiguration → ℝ} (lg : ∀ n, SpinLocal (T n) (G n))
    (hg : ∀ n τ, |G n τ| ≤ 1) {u : ℕ → Lp ℝ 2 P}
    (hu : ∀ n, u n =ᵐ[P] fun ω => G n (σ n ω)) {ε : ℝ} (he : 0 < ε) :
    ∃ k, ∀ᶠ n in atTop,
      dist ((spinSpace (hσ n) (S n)).starProjection (u n))
        ((spinSpace (hσ n) (A k n)).starProjection (u n)) ≤ ε := by
  obtain ⟨q⟩ := exists_power ν
  obtain ⟨γ, s, t, hγ, ht⟩ := hΓ.tubes
  let L := (eVariationOn γ (Set.Icc s t)).toReal
  have hd := half_pos hD
  have hc := q.cost_pos (L := L) ENNReal.toReal_nonneg hd
  have hw := hδ.2.add hδ.2
  rw [add_zero] at hw
  obtain ⟨k, h₁, h₂, h₃⟩ := ((hδ.2.eventually_le_const hd).and
    ((q.eventually_small hw hd).and ((q.tendsto_cost hw L (D / 2)).eventually_le_const he))).exists
  refine ⟨k, ?_⟩
  filter_upwards [ha.2.eventually_le_const (hδ.1 k), hA k, hT] with n hn hm hT'
  have hle : δ k + a n ≤ δ k + δ k := add_le_add_right hn _
  have hs := (mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 3 * (q.b : ℝ))).trans h₂
  have ht' : ∀ x ∈ S n \ A k n, InTube γ s t (δ k) (point (a n) (1, 0) x) :=
    fun _ hx => ht _ _ (hm.2 _ hx).2
  have hfar := fun x hx y hy => band_distance (ha.1 n) (hm.2 x hx).1 (hT' y hy) (Set.Subset.refl Γ)
    (hm.2 x hx).2 h₁
  have hr := q.record_error ν (A k n) (ha.1 n) (hδ.1 k).le hd hs hγ
    (fun _ hx => (hm.2 _ hx).1) ht' hfar (lg n) (hg n)
  rw [Finset.union_sdiff_of_subset hm.1] at hr
  rw [← sq_le_sq₀ dist_nonneg he.le, spin_projection_dist_sq (hσ n) _ _ (lg n) (hu n)]
  have hn₀ := ha.1 n
  have hk := hδ.1 k
  have hcost := (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) hle q.residual_pos.le) hc.le).trans h₃
  exact hr.trans (pow_le_pow_left₀ (by change 0 ≤ q.cost L (D / 2) * _; positivity) hcost 2)

theorem trim_approximation (ha : IsVanishingMesh a) (hδ : IsVanishingMesh δ)
    (hσ : ∀ n, MeasurePreserving (σ n) P ν.val.toMeasure)
    (hΓ : CurveCover Γ) (hA : ThinRetreat a δ Γ S A) :
    BandApproximation J (fun n => spinSpace (hσ n) (S n))
      (fun k n => spinSpace (hσ n) (A k n)) (remote a σ Γ J) := by
  rintro _ ⟨r, z, ⟨D, T, G, u, hD, hT, lg, hg, hu, heq⟩, rfl⟩ ε hε
  obtain ⟨k, hk⟩ := trim_close ha hδ hσ hΓ hA hD hT lg hg heq
    (show 0 < ε / (|r| + 1) by positivity)
  refine ⟨k, fun n => r • u n, ?_, ?_⟩
  · rw [map_smul]
    exact hu.const_smul r
  filter_upwards [hk] with n hn
  rw [map_smul, map_smul, dist_smul₀, Real.norm_eq_abs]
  have hh := (le_div_iff₀' (by positivity : 0 < |r| + 1)).mp hn
  exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) dist_nonneg).trans hh

end UniqueCFT.Narrow.Germ
end
