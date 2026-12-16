module

public import UniqueCFT.Lattice.Transfer.FarBound
public import UniqueCFT.Entropy.Transfer.GermClosure
import Mathlib.Tactic.Positivity

/-!
# Exhaustion input for unbounded records on the magnetic realization
-/

@[expose] public section
noncomputable section

namespace UniqueCFT.Transfer

open MeasureTheory Filter Metric Bornology Entropy Entropy.Kosaki Mixing Narrow.Germ
open QFTInfra.Foundation QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology Classical

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {k : ℕ}

def compactTests (μ : FieldLaw) : Set (Lp ℝ 2 μ.toMeasure) :=
  {v | ∃ (k : ℕ) (f : Fin k → RealTest) (G : (Fin k → ℝ) → ℝ) (C : ℝ),
    (∀ i, HasCompactSupport ⇑(f i)) ∧ Continuous G ∧ (∀ y, |G y| ≤ C) ∧
    v =ᵐ[μ.toMeasure] cylinderTest f G}

theorem dense_compactTests (μ : FieldLaw) : Dense (compactTests μ) := by
  refine Metric.dense_iff.mpr fun b ε hε => ?_
  obtain ⟨k, f, G, C, hf, hG, hC, v, hv, hd⟩ := Coupling.exists_cylinder_univ b (half_pos hε)
  exact ⟨v, mem_ball.mpr ((dist_comm _ _).trans_lt (hd.trans_lt (half_lt_self hε))),
    k, f, G, C, hf, hG, hC, hv⟩

theorem Realization.far_test (r : Realization ν p a μ) (S : ℕ → Finset Site)
    (hS : ∀ᶠ n in atTop, ∀ i ∈ S n, i 0 = 0) :
    ∃ D : Set (Lp ℝ 2 μ.toMeasure), Dense D ∧ ∀ x ∈ D, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ m : ℕ in atTop, ∃ u : ℕ → Lp ℝ 2 (Coupling.law μ),
      Tendsto u atTop (𝓝 (bulkMap μ x)) ∧ ∀ᶠ n in atTop,
        dist ((spinSpace (r.measure n) (S n)).starProjection (u n))
          ((spinSpace (r.measure n) ((S n).filter (fun i => planePoint (a n) i ∈
            closedBall (0 : ℂ) m))).starProjection (u n)) ≤ ε := by
  refine ⟨_, dense_compactTests μ, ?_⟩
  rintro x ⟨k, f, G, C, hf, hG, hC, hx⟩ ε hε
  let V := ⋃ i, tsupport ⇑(f i)
  have hV : IsCompact V := isCompact_iUnion fun i => hf i
  obtain ⟨s, hs⟩ := hV.isBounded.exists_norm_le
  have hf' (i : Fin k) : HasCompactSupport ⇑(f i) ∧ tsupport ⇑(f i) ⊆ V :=
    ⟨hf i, Set.subset_iUnion (fun j => tsupport ⇑(f j)) i⟩
  obtain ⟨T, F, u, ht, hl, hb, hu, he⟩ := r.cylinder f hf' hG hC hx
  let L := |C| + 1
  have hL : 0 < L := by unfold L; positivity
  have hT (n) (i) (hi : i ∈ T n) : ‖latticePoint (a n) i‖ ≤ |s| + 1 :=
    (hs _ (ht n i hi)).trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
  let G' n τ := L⁻¹ * F n τ
  have lg (n) : SpinLocal (T n) (G' n) := fun y z h => congrArg (L⁻¹ * ·) (hl n y z h)
  have hg (n τ) : |G' n τ| ≤ 1 := by
    unfold G'
    rw [abs_mul, abs_of_pos (inv_pos.mpr hL), inv_mul_le_iff₀ hL, mul_one]
    exact (hb n τ).trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
  have hu' (n : ℕ) : (L⁻¹ • u n : Lp ℝ 2 (Coupling.law μ)) =ᵐ[Coupling.law μ]
      fun ω => G' n (r.spin n ω) := by
    filter_upwards [Lp.coeFn_smul L⁻¹ (u n), he n] with ω h₁ h₂
    rw [h₁, Pi.smul_apply, h₂]
    rfl
  filter_upwards [crop_close r.limit.1 r.measure hS (by positivity : 0 < |s| + 1)
    hT lg hg (u := fun n => L⁻¹ • u n) hu' (div_pos hε hL)] with m hm
  refine ⟨u, hu, ?_⟩
  filter_upwards [hm] with n hn
  rw [map_smul, map_smul, dist_smul₀, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hL),
    inv_mul_le_iff₀ hL, mul_div_cancel₀ _ hL.ne'] at hn
  exact hn

end UniqueCFT.Transfer
end
