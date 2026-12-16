module

public import UniqueCFT.Lattice.ExternalField.BandCost

/-!
# Product decay along disjoint lattice bands

Select any nonempty subset of the successive open bands. The remaining
bands may be used as gaps. The multiplicative constant depends on the
number of selected bands and their aspect ratio only, and each cost
can be read from fields on its own open band.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Mixing

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid
open IsingI.Harnack

variable {D : Finset Site} (o : Site) (g : ↥D → ℝ) (r : ℕ → ℕ) (m : ℕ)
    (hr : ∀ i ≤ m, r i < r (i + 1))
    (I : Finset ℕ) (hne : I.Nonempty) (hI : ∀ i ∈ I, i ≤ m)
    {L : ℝ} (hL : ∀ i ∈ I, bandCost D o (r i) (r (i + 1)) g ≤ L)

include hr in
private theorem first_radius_le (i : ℕ) (hi : i ≤ m + 1) : r 0 ≤ r i := by
  induction i with
  | zero => exact le_rfl
  | succ i ih => exact (ih (by omega)).trans (hr i (by omega)).le

include hr hne hI hL in
theorem crossRatioBound_band_chain :
    CrossRatioBound
      (blockWeight (coupling (graph D)) g (surface D o (r 0)) (surface D o (r (m + 1))))
      (1 + Real.exp L ^ I.card * ∏ i ∈ I, bandCost D o (r i) (r (i + 1)) g) := by
  let B := fun i => surface D o (r i)
  have hsep : ∀ i < m, Separates (coupling (graph D)) (B 0) (B (i + 1)) (B (i + 2)) := by
    intro i hi
    have hs : B 0 ⊆ inside D o (r (i + 1)) :=
      (surface_subset_inside D o _).trans (inside_mono D o _ (first_radius_le r m hr _ (by omega)))
    exact separates_inside hs (fun j hj =>
      (hr (i + 1) hi).trans_eq ((mem_surface.mp hj).symm))
  let d := fun i => Real.exp L * bandCost D o (r i) (r (i + 1)) g
  have hd : ∀ i ∈ I, 0 ≤ d i := fun i hi =>
    mul_nonneg (Real.exp_pos _).le (bandCost_nonneg o (hr i (hI i hi)) g)
  have h : ∀ i ∈ I, CrossRatioBound
      (blockWeight (coupling (graph D)) g (B i) (B (i + 1))) (1 + d i) := by
    intro i hi
    have hstep := hr i (hI i hi)
    exact (crossRatioBound_bandCost o hstep g).exp_to_linear
      (blockWeight_nonneg _ _ _ _) (bandCost_nonneg o hstep g) (hL i hi)
  simpa only [B, d, Finset.prod_mul_distrib, Finset.prod_const] using
    blockWeight_chain_crossRatioBound _ g B m hsep I hne hI d hd h

include hr hne hI hL in
theorem bandCost_chain_le :
    bandCost D o (r 0) (r (m + 1)) g ≤
      Real.exp L ^ I.card * ∏ i ∈ I, bandCost D o (r i) (r (i + 1)) g := by
  have he := (first_radius_le r m hr m (by omega)).trans_lt (hr m le_rfl)
  exact (crossRatioBound_band_chain o g r m hr I hne hI hL).extremeLogOdds_le_excess
    (blockWeight_pos _ _ _ _ (surface_disjoint D o he))
    (mul_nonneg (pow_nonneg (Real.exp_pos _).le _) (Finset.prod_nonneg fun i hi =>
      bandCost_nonneg o (hr i (hI i hi)) g))

/-- Uniform version for arbitrary inner and outer observations. The
separation and aspect ratio requirements apply only to selected bands. -/
theorem exists_crossRatioBound_across_chain (ν : CriticalState) (k : ℕ) (hk : 0 < k) :
    ∃ (b : ℕ) (L : ℝ), 1 ≤ b ∧ 0 ≤ L ∧
    ∀ (D : Finset Site) (o : Site) (g : ↥D → ℝ) (r : ℕ → ℕ) (m : ℕ),
      (∀ i ≤ m, r i < r (i + 1)) →
    ∀ I : Finset ℕ, I.Nonempty → (∀ i ∈ I, i ≤ m) →
      (∀ i ∈ I, b ≤ r (i + 1) - r i) →
      (∀ i ∈ I, r i ≤ k * (r (i + 1) - r i)) →
    ∀ S T : Finset ↥D, S ⊆ inside D o (r 0) → T ⊆ outside D o (r (m + 1)) →
    CrossRatioBound (blockWeight (coupling (graph D)) g S T)
      (1 + Real.exp L ^ I.card * ∏ i ∈ I, bandCost D o (r i) (r (i + 1)) g) := by
  obtain ⟨b, A, hb, hA, h⟩ := exists_bandCost_bound ν k hk
  refine ⟨b, A, hb, hA, ?_⟩
  intro D o g r m hr I hne hI hwidth hsize S T hS hT
  have he := (first_radius_le r m hr m (by omega)).trans_lt (hr m le_rfl)
  exact crossRatioBound_across_band he hS hT
    (crossRatioBound_band_chain o g r m hr I hne hI
      (fun i hi => h D o _ _ (hwidth i hi) (hsize i hi) g))

end UniqueCFT.Mixing
end
