module

public import StressTensor.Ward.Covariant

/-! Re-anchor every occupied label at its actual lattice center and
average over grid offsets. The factor is the reciprocal cell volume,
including when the magnetic windows overlap the displaced cell. -/

@[expose] public section
noncomputable section
namespace StressTensor.Ward

open MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open StressTensor.Affine (Space select visible)
open scoped BigOperators

variable (ν : CriticalState) {D T : Finset Site} {s : ℕ} {o : Site}
    {m : ℕ} (z : ℝ → NormalizationFactor) (a : ℝ) (f : Fin m → RealTest)

theorem reanchor_fluctuation (hs : 0 < s) (ho : o ∈ D) (j : Affine.Label D s o)
    (hj : Affine.center D s o j ∈ D) (b : Site → ℝ) (U : Variation)
    (σ : SpinConfiguration) (w : Noise D) :
    fluctuation ν D b U.1 U.2 (Affine.label D s o) j σ w =
      fluctuation ν D b U.1 U.2 (Affine.label D s (Affine.center D s o j))
        (Affine.origin D s (Affine.center D s o j)) σ w := by
  have h : Affine.Covariance ν D D b b U.1 U.1 U.2 U.2 id (LinearIsometryEquiv.refl ℝ _) :=
    ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  rw [← Affine.reanchor_origin hs ho j hj]
  refine fluctuation_covariant h _ _ _ ?_ j σ w
  intro S x
  have he : visible D (Affine.label D s (Affine.center D s o j))
      (S.map (Affine.reanchor hs ho j hj).toEmbedding) = visible D (Affine.label D s o) S := by
    ext i
    simp only [visible, Finset.mem_filter, Finset.mem_univ, true_and,
      ← Affine.reanchor_label hs ho j hj]
    simp
  rw [he]
  rfl

def centeredSum (D T : Finset Site) (s : ℕ) (U : Site → Variation)
    (v : Fin m → Site → ℝ) :=
  (s : ℝ)^(-3 : ℝ) * ∑ x ∈ T, anchored ν (Finset.Subset.refl D) s x (U x) v

theorem averaged_eq (hs : 0 < s) (hD : ∀ e : Affine.Offset s, e.val ∈ D)
    (hT : T ⊆ D) (U : Site → Variation) (hU : ∀ x, x ∉ T → U x = 0) :
    averaged ν D s z a f U =
      centeredSum ν D T s U (fun i => meshWeight z a (f i)) := by
  rw [centeredSum, ← Affine.average_by_offset hs hT]
  simp only [averaged, Fintype.expect_eq_sum_div_card, Experiment.based, Experiment.total,
    Function.comp_apply]
  refine congrArg (· / _) (Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun j _ => ?_)
  let x := Affine.center D s e.val j
  change (experiment ν D s e.val z a f).pairing ν j (U x) =
    if x ∈ T then anchored ν (Finset.Subset.refl D) s x (U x)
      (fun i => meshWeight z a (f i)) else 0
  by_cases hx : x ∈ T
  · rw [ite_eq_left hx]
    refine (grid_pairing ν D s e.val z a f j (U x)).trans ?_
    apply integral_congr_ae
    refine .of_forall fun σ => integral_congr_ae (.of_forall fun w => ?_)
    exact congrArg (· * _) (reanchor_fluctuation ν hs (hD e) j (hT hx) _ (U x) σ w)
  rw [ite_eq_right hx, hU x hx]
  simpa only [zero_smul, zero_mul] using
    (experiment ν D s e.val z a f).pairing_smul ν j (0 : Variation) 0

end StressTensor.Ward
end
