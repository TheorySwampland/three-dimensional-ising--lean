module

public import StressTensor.Ward.Report
public import StressTensor.Affine.Response

/-! Actual finite observations, with arbitrary cell partitions and positive
mesh. Their response has an all-orders limit even with no restrictions on
the growth of the observation region or the strength of its noise. -/

@[expose] public section
noncomputable section
namespace StressTensor.Ward

open Filter MeasureTheory ProbabilityTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology

/-- A velocity and an independent scalar gain, in lattice coordinates. -/
abbrev Variation := (Site → Point 2) × (Site → ℝ)

def deformation (a w : ℝ) (v : Fin 3 → RealTest) : Variation :=
  (latticeVelocity a v, latticeGain a w v)

/-- A finite observation with a specified partition and centers.
All of this data is allowed to vary with the mesh. -/
structure Experiment where
  D : Finset Site
  b : Site → ℝ
  Index : Type
  [finite : Fintype Index]
  [decideIndex : DecidableEq Index]
  label : ↥D → Index
  center : Index → Site
  F : Affine.Space D → ℝ

attribute [instance] Experiment.finite Experiment.decideIndex

variable {m : ℕ} {f : Fin m → RealTest} {a : ℝ} {z : ℝ → NormalizationFactor}
  {ν : CriticalState} {μ : FieldLaw}

/-- All magnetic legs are covered. No separation from a tensor cell,
or even between two magnetic legs, is imposed. -/
structure Valid (P : Experiment) (z : ℝ → NormalizationFactor) (a : ℝ)
    (f : Fin m → RealTest) : Prop where
  covered : Covers P.D a f
  visible : ∀ x ∈ P.D, P.b x ≠ 0
  wick : IsReadout P.D P.b z a f P.F

theorem exists_experiment (z : ℝ → NormalizationFactor) (ha : 0 < a)
    (hf : IsCompactFamily f) : ∃ P : Experiment, Valid P z a f := by
  obtain ⟨D, hD⟩ := exists_cover ha hf
  obtain ⟨F, hF⟩ := exists_readout D (fun _ => 1) z a f
  exact ⟨{ D := D, b := fun _ => 1, Index := ↥D, label := id, center := Subtype.val, F := F },
    hD, fun _ _ => one_ne_zero, hF⟩

namespace Experiment

variable (P : Experiment) (ν : CriticalState)

/-- Centered contribution from a single cell, with all real and
substitute noise retained in the covariance. -/
def pairing (i : P.Index) (u : Variation) : ℝ :=
  covariance (Affine.increment ν P.D P.b u.1 u.2 P.label i)
    (P.F ∘ Affine.Y P.D P.b P.label Finset.univ) (Affine.law ν P.D)

theorem readout_l2 (hp : Valid P z a f) :
    MemLp (P.F ∘ Affine.Y P.D P.b P.label Finset.univ) 2 (Affine.law ν P.D) :=
  (Local.memLp_report (Affine.prior ν P.D) (Affine.signal P.D P.b)
    (Affine.prior_nonneg ν P.D) (Affine.prior_total ν P.D) P.F hp.wick.wick.cont.measurable
    (fun _ => hp.wick.wick.l2 _)).comp_measurePreserving (Affine.full_preserving ν P.D P.b P.label)

theorem pairing_add (hp : Valid P z a f) (i : P.Index) (u t : Variation) :
    P.pairing ν i (u + t) = P.pairing ν i u + P.pairing ν i t := by
  have he :
      Affine.increment ν P.D P.b (u + t).1 (u + t).2 P.label i =
        Affine.increment ν P.D P.b u.1 u.2 P.label i +
          Affine.increment ν P.D P.b t.1 t.2 P.label i := by
    simp only [Affine.increment, Prod.fst_add, Prod.snd_add, Affine.direction_add,
      Local.increment_add]
  unfold pairing
  rw [he]
  exact covariance_add_left (Affine.increment_lp _ _ _ _ _ _ _)
    (Affine.increment_lp _ _ _ _ _ _ _) (P.readout_l2 ν hp)

theorem pairing_smul (i : P.Index) (u : Variation) (c : ℝ) :
    P.pairing ν i (c • u) = c * P.pairing ν i u := by
  simp only [pairing, Affine.increment, Prod.smul_fst, Prod.smul_snd, Affine.direction_smul,
    Local.increment_smul, covariance_smul_left]

/-- Linearity of the full centered test pairing at each reveal location. -/
def reading (hp : Valid P z a f) (i : P.Index) : Variation →ₗ[ℝ] ℝ where
  toFun := P.pairing ν i
  map_add' := P.pairing_add ν hp i
  map_smul' c u := P.pairing_smul ν i u c

def total (U : P.Index → Variation) : ℝ := ∑ i, P.pairing ν i (U i)

theorem total_add (hp : Valid P z a f) (U V : P.Index → Variation) :
    P.total ν (U + V) = P.total ν U + P.total ν V := by
  simp only [total, Pi.add_apply, P.pairing_add ν hp, Finset.sum_add_distrib]

/-- The whole signal may be simultaneously perturbed in displacement and
amplitude. All choices of the partition give the identical spin reading. -/
theorem displacement (ha : 0 < a) (hp : Valid P z a f) (w : ℝ) (v : Fin 3 → RealTest) :
    P.total ν (fun _ => deformation a w v) = sourceMoment ν z w a v f :=
  hp.wick.cells ν ha hp.covered hp.visible w v (Affine.Y P.D P.b P.label)
    (Affine.Y_score_lp ν P.D P.b _ _ P.label)
    (Affine.full_preserving ν P.D P.b P.label)
    (Affine.empty_full_independent ν P.D P.b P.label)

end Experiment

/-- No joint coupling between the instruments at different scales is
needed for this limit of the true summed increments. -/
theorem displacement_limit (hl : IsFieldLimit ν (𝓝[>] 0) id z μ)
    (hf : IsCompactFamily f) (P : ℝ → Experiment)
    (hp : ∀ᶠ a in 𝓝[>] (0 : ℝ), Valid (P a) z a f)
    (w : ℝ) (v : Fin 3 → RealTest) :
    Tendsto (fun a => (P a).total ν (fun _ => deformation a w v))
      (𝓝[>] 0) (𝓝 (response μ w v f)) := by
  refine (source_limit hl hf w v).congr' ?_
  filter_upwards [self_mem_nhdsWithin, hp] with a ha hv
  exact ((P a).displacement ν ha hv w v).symm

end StressTensor.Ward
end
