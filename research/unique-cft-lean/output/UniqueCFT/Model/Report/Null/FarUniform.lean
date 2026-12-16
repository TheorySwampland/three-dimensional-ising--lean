module

public import UniqueCFT.Model.Report.Null.FarExpansion
public import UniqueCFT.Lattice.Report.Arc.Far.UniformRemainder

/-! Spectral truncation against external marks, uniformly over all
insertions. The cost in the separation scale is paid before the
seminorm order of the varying insertion is chosen. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open _root_.UniqueCFT.Radial (level finite_levels)
open Arc (Mark Local MeanContinuous)
open Arc.Far
open scoped Classical TensorProduct

variable {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ} {μ : FieldLaw} {Δ : ℝ}
    (hμ : IsSubsequentialScalingLimit ν p mesh μ) (hcf : IsConformalField μ Δ)
    {A Y : Type} [CommRing A] [Algebra ℝ A] [Fintype Y] {B : Base A}
    {w : Radial.Weight} {a : Y} {q : A ⊗[ℝ] Radial.Space Y}
    {ι τ : Type*} {C : ℝ} {U : ℕ} (g : ι → Sample τ C U)
    {J : ι → Local A Y} {ℓ : Local A Y →ₗ[A] A}
    (L : ∀ e, Local A Y →ₗ[A] Mark A ↥(level hcf.1 e))
    (M : ∀ e, Mark A ↥(level hcf.1 e) →ₗ[A] Local A Y)

omit [Fintype Y] in
theorem remove_all_levels (hlm : ∀ e v, L e (M e v) = v)
    (ho : ∀ e f, e ≠ f → (L e).comp (M f) = 0) (V : Local A Y) (D : ℕ) :
    ∀ e ∈ Set.Icc (0:ℝ) D,
      L e (V - ∑ d ∈ insert 3 (retainedLevels hμ hcf 0 D), M d (L d V)) = 0 := by
  intro e he
  by_cases hs : e ∈ (finite_levels hμ hcf D).toFinset
  · have hh : e ∈ insert 3 (retainedLevels hμ hcf 0 D) :=
      Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hs,he.1⟩)
    exact expand_remaining hlm ho V (D := insert 3 (retainedLevels hμ hcf 0 D))
      (fun _ h h' => (h' h).elim) e hh
  exact absent_level hμ hcf he hs _

variable [FiniteDimensional ℝ A]

set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 700000 in
theorem far_uniform
    (hlm : ∀ e v, L e (M e v) = v)
    (ho : ∀ e f, e ≠ f → (L e).comp (M f) = 0)
    (hL : let _ := localTopology Y; ∀ e, ScalarRead (L e))
    (hfo : ∀ m p : ℕ, ∃ D : ℕ, ∀ V : Local A Y, (∀ e ∈ Set.Icc (0:ℝ) D, L e V = 0) →
      FiniteOrder m p (fun k => Resampling.project B w a q k V))
    (hJ : Framed ((Sample.scale τ C U).pull g) (fun i => (g i).u) (fun i => (g i).width) J)
    (hℓ : MeanContinuous ℓ) (hz : ∀ X ∈ Resampling.extended B w a q, ℓ X = 0)
    (hq : Resampling.RegularEnergy w a q) (l : A →ₗ[ℝ] ℝ) :
    ∃ Q : ℕ, ∀ N : ℕ, ∃ D p : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∀ V : Local A Y, ∀ i,
      (g i).R ^ N * |l (ℓ (Arc.prod A Y (J i) (shiftA A Y (g i).u V))) -
        ∑ e ∈ insert 3 (retainedLevels hμ hcf 0 D),
          l (ℓ (Arc.prod A Y (J i) (shiftA A Y (g i).u (M e (L e V)))))| ≤
        K * (g i).H ^ Q * total p V := by
  obtain ⟨p,Q,hh⟩ := Sample.mean_error g hJ hℓ hz hq l
  refine ⟨Q,fun N => ?_⟩
  obtain ⟨D,hd⟩ := hfo N p
  let S := insert 3 (retainedLevels hμ hcf 0 D)
  let F i := remainderRead L M S (insertionRead ℓ l (J i) (g i).u)
  have hc : let _ := localTopology Y; ∀ i c, Continuous
      (fun f : ↥(localized Y) => F i (c ⊗ₜ[ℝ] f)) :=
    fun i c => remainderRead_continuous M hL hℓ l S (J i) (g i).u c
  have hb (V : Local A Y) : ∃ K : ℝ, ∀ i, (g i).R^N * |F i V| ≤ K * (g i).H^Q := by
    obtain ⟨K,_,h⟩ := hh N _ (hd _ (remove_all_levels hμ hcf L M hlm ho V D))
    refine ⟨K,fun i => ?_⟩
    rw [show F i V = _ from remainderRead_apply M S _ _]
    simpa only [S,map_sub,map_sum] using! h i
  obtain ⟨s,K,hK,h⟩ := scaled_read F (fun i => (g i).H^Q) (fun i => (g i).R^N)
    (fun i => pow_pos (zero_lt_one.trans_le (g i).large) _)
    (fun i => pow_nonneg (zero_le_one.trans (g i).wide) _) hc hb
  refine ⟨D,s,K,hK,fun V i => ?_⟩
  have he := h V i
  rw [show F i V = _ from remainderRead_apply M S _ _] at he
  exact he

end UniqueCFT.Report.Null
end
