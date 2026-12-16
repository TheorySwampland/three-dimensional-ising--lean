module

public import UniqueCFT.Lattice.ExternalField.BandChain
public import UniqueCFT.Lattice.ExternalField.VisibleScale
public import UniqueCFT.Lattice.Contact.BandProduct
import Mathlib.Tactic.Positivity

/-!
# Mean cost across a chain of separated bands

First apply the deterministic separator bound in the actual field.
Then take the average of the product, using independent Gaussian
directions and the separated input spin comparison. The resulting
bound contains a product of ordinary one-band means.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Mixing

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid
open Observation.Gibbs MeasureTheory

theorem exists_mean_chain_bound (ν : CriticalState) (k : ℕ) (hk : 0 < k)
    {M : ℝ} (hM : 0 < M) :
    ∃ (n : ℕ) (C : ℝ), 1 ≤ n ∧ 0 < C ∧
    ∀ (D U : Finset Site) (o : Site) (r R w : ℕ) (ℓ ℓ' : ℝ),
      r < R → R ≤ k * w → (n : ℝ) ≤ ℓ → (n : ℝ) ≤ ℓ' → ℓ ≤ w →
    ∀ (f : ℕ → ℕ) (N : ℕ) (I : Finset ℕ), I.Nonempty → (∀ i ∈ I, i ≤ N) →
      (∀ i ≤ N, f i < f (i + 1)) → r ≤ f 0 → f (N + 1) ≤ R →
      (∀ i ∈ I, f (i + 1) ≤ R) → (∀ i ∈ I, f i + 4 * w = f (i + 1)) →
      (∀ i ∈ I, ∀ j ∈ I, i < j → f (i + 1) + 4 * w ≤ f j) →
    ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] (v : ↥D → E) (u : ↥U → E),
      PairedInput v u M ℓ ℓ' →
      (∫ g, bandCost D o r R g ∂arrayFieldLaw v u) ≤
        C ^ I.card * ∏ i ∈ I, ∫ g, bandCost D o (f i) (f (i + 1)) g ∂arrayFieldLaw v u := by
  obtain ⟨b, L, hb, _, hchain⟩ := exists_crossRatioBound_across_chain ν k hk
  obtain ⟨a, P, ha, hP, hvisible⟩ := exists_visible_product ν k hM
  have hP' := zero_lt_one.trans_le hP
  refine ⟨max a b, Real.exp L * P, ha.trans (le_max_left _ _), by positivity, ?_⟩
  intro D U o r R w ℓ ℓ' hr hR hl hl' hw f N I hne hI hf hstart hfinish hu hwidth hgap
    E _ _ _ _ _ v u hpair
  have hfw : ∀ i ∈ I, f i < f (i + 1) := fun i hi => hf i (hI i hi)
  have hbw : b ≤ w := (le_max_right a b).trans (Nat.cast_le.mp (hl.trans hw))
  have hstep : ∀ i ∈ I, w ≤ f (i + 1) - f i := by
    intro i hi
    have := hwidth i hi
    omega
  have hsize : ∀ i ∈ I, f i ≤ k * (f (i + 1) - f i) :=
    fun i hi => (hfw i hi).le.trans ((hu i hi).trans
      (hR.trans (Nat.mul_le_mul_left _ (hstep i hi))))
  let μ := arrayFieldLaw v u
  let F := fun i g => bandCost D o (f i) (f (i + 1)) g
  have hcost (g : ↥D → ℝ) :
      bandCost D o r R g ≤ Real.exp L ^ I.card * ∏ i ∈ I, F i g := by
    have h := hchain D o g f N hf I hne hI (fun i hi => hbw.trans (hstep i hi))
      hsize (surface D o r) (surface D o R)
      ((surface_subset_inside D o r).trans (inside_mono D o _ hstart))
      ((surface_subset_outside D o R).trans (outside_anti D o _ hfinish))
    exact h.extremeLogOdds_le_excess (blockWeight_pos _ _ _ _ (surface_disjoint D o hr))
      (mul_nonneg (pow_nonneg (Real.exp_pos _).le _)
        (Finset.prod_nonneg fun i hi => bandCost_nonneg o (hfw i hi) g))
  have h₁ : (a : ℝ) ≤ ℓ := (Nat.cast_le.mpr (le_max_left a b)).trans hl
  have h₂ : (a : ℝ) ≤ ℓ' := (Nat.cast_le.mpr (le_max_left a b)).trans hl'
  have hv := hvisible D U o f I R w ℓ ℓ' (by omega) hR h₁ h₂ hw hu hgap v u hpair
  have hj := band_product_bound o f I (visibleBand v u o f) hpair.orthogonal hfw
    (fun i hi j hj hij => (Nat.le_add_right _ _).trans (hgap i hi j hj hij))
    (fun _ _ _ hx hx' _ hy => not_visibleBand hx hx' hy) hv
  have h := integral_mono (integrable_bandCost o hr μ)
    ((integrable_band_product o f I hfw μ).const_mul (Real.exp L ^ I.card)) hcost
  rw [integral_const_mul] at h
  rw [mul_pow, mul_assoc]
  exact h.trans (mul_le_mul_of_nonneg_left hj (pow_nonneg (Real.exp_pos _).le _))

end UniqueCFT.Mixing
end
