module

public import UniqueCFT.Lattice.Report.AnnulusObservation
public import UniqueCFT.Lattice.Report.SpinLoss
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! A positive common finite report for a neighborhood of a magnetic
tangent. Every label controls the full microscopic exterior density.
The proof starts directly from the infinite critical free state. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open Filter QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Annulus (core zone)
open scoped Classical Topology

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
  {r R t T U ε : ℝ} {a : ℕ → ℝ}

private theorem interpolation (hr : r < R) {m : ℕ} (hm : 0 < m) :
    ∃ f : ℕ → ℝ, (∀ j ≤ m, f j ∈ Set.Icc r R) ∧ ∀ j, f j < f (j+1) := by
  let d := (R-r) / m
  have hd : 0 < d := div_pos (sub_pos.mpr hr) (by positivity)
  have he : (m : ℝ) * d = R-r := mul_div_cancel₀ _ (by positivity)
  refine ⟨fun j => r + j * d, ?_, ?_⟩
  · intro j hj
    have hj' : (j : ℝ) ≤ m := by exact_mod_cast hj
    exact ⟨le_add_of_nonneg_right (by positivity),
      by linarith only [he, mul_le_mul_of_nonneg_right hj' hd.le]⟩
  · intro j
    push_cast
    linarith only [hd]

private theorem decreasing (ht : t < T) {m : ℕ} (hm : 0 < m) :
    ∃ f : ℕ → ℝ, (∀ j ≤ m, f j ∈ Set.Icc t T) ∧ ∀ j, f (j+1) < f j := by
  obtain ⟨f, hf, h⟩ := interpolation (neg_lt_neg ht) hm
  refine ⟨fun j => -f j, fun j hj => ?_, fun j => neg_lt_neg (h j)⟩
  have hh := hf j hj
  exact ⟨by linarith only [hh.2], by linarith only [hh.1]⟩

/-- The sensor is independent of mesh. Each microscopic table below
uses the true spin marginal at that mesh. -/
def Letter (ν : CriticalState) (p : NormalizationTest) (μ : FieldLaw)
    (u v U ε : ℝ) {A : Type} [Fintype A] (F : Sensor A) : Prop :=
  (∃ c > 0, ∀ ω i, c ≤ (F.read ω).mass i) ∧
  ∀ᶠ b in atField ν p μ, F.Supported ν p b (core u b) ∧
    ∀ i, loss (microscopic ν (core u b)) (microscopic ν (zone v U b))
      (F.rule ν p b (core u b)) (kernel ν (core u b) (zone v U b)) i ≤ ε

/-- Arbitrary disjoint radial intervals are allowed for selecting the
inner and outer reporting radii. Only strict gaps between them matter. -/
theorem exists_regular_letter_atField (ν : CriticalState) (p : NormalizationTest) (μ : FieldLaw)
    [NeBot (atField ν p μ)] (hr : 0 < r) (hR : r < R) (ht : R < t) (hT : t < T)
    (hU : T ≤ U) (he : 0 < ε) :
    ∃ u ∈ Set.Icc r R, ∃ v ∈ Set.Icc t T, ∃ (A : Type) (_ : Fintype A) (F : Sensor A),
      (∃ m > 0, F.Regular u m) ∧ Letter ν p μ u v U ε F := by
  obtain ⟨C, hc, hbound⟩ := Annulus.exists_bound ν (hr.trans hR) ht
  let ρ := min (ε / 8) (1 / 2)
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hsmall : ρ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hε : 8 * ρ ≤ ε := (le_div_iff₀' (by norm_num : (0 : ℝ) < 8)).mp (min_le_left _ _)
  obtain ⟨m, hm⟩ := exists_nat_gt (4 * C^2 / ρ^3)
  have hm' : 0 < m := (Nat.cast_pos (α := ℝ)).mp (lt_of_le_of_lt (by positivity) hm)
  have hlong := ((div_lt_iff₀ (pow_pos hρ 3)).mp hm).le
  obtain ⟨u, hu, hinc⟩ := interpolation hR hm'
  obtain ⟨v, hv, hdec⟩ := decreasing hT hm'
  have hi (j : ℕ) (hj : j < m) : Observes ν p μ (core (u j)) (zone (v j) U)
      (core (u (j+1))) (u (j+1)) :=
    Annulus.observes_inner ν p μ (hr.trans_le (hu j hj.le).1) (hinc j)
      (((hu (j+1) hj).2.trans_lt ht).trans_le (hv j hj.le).1) U
  have ho (j : ℕ) (hj : j < m) : Observes ν p μ (zone (v j) U)
      (core (u (j+1))) (zone (v (j+1)) U) (v j) :=
    Annulus.observes_outer ν p μ (hr.trans_le (hu (j+1) hj).1)
      (((hu (j+1) hj).2.trans_lt ht).trans_le (hv (j+1) hj).1)
      (hdec j) ((hv j hj.le).2.trans hU)
  have hb (j : ℕ) (hj : j ≤ m) : ∀ᶠ b in atField ν p μ, ∀ z,
      |kernel ν (core (u j) b) (zone (v j) U b) z| ≤ C := by
    filter_upwards [atField_pos, hbound.filter_mono inf_le_left] with b hpos hb'
    apply hb' _ _ (Annulus.core_mono hpos (hu j hj).2)
    intro i hi'
    exact (Nat.floor_mono (div_le_div_of_nonneg_right (hv j hj).1 hpos.le)).trans
      (Annulus.zone_outer hi').le
  obtain ⟨j, hj, A, hA, F, hf, hgood⟩ := Panel.exists_good_of_observations
    (s := fun j => core (u j)) (t := fun j => zone (v j) U) (u := u) (v := v)
    hρ hsmall (zero_lt_one.trans_le hc) hm' hlong hb hi ho
  obtain ⟨c, hc', hreg⟩ := hf
  exact ⟨u j, hu j hj.le, v j, hv j hj.le, A, hA, F, ⟨c, hc', hreg⟩,
    ⟨c, hc', hreg.lower⟩, hgood.mono fun _ h =>
    ⟨h.1, fun i => (h.2 i).trans hε⟩⟩

theorem exists_letter_atField (ν : CriticalState) (p : NormalizationTest) (μ : FieldLaw)
    [NeBot (atField ν p μ)] (hr : 0 < r) (hR : r < R) (ht : R < t) (hT : t < T)
    (hU : T ≤ U) (he : 0 < ε) :
    ∃ u ∈ Set.Icc r R, ∃ v ∈ Set.Icc t T, ∃ (A : Type) (_ : Fintype A) (F : Sensor A),
      Letter ν p μ u v U ε F := by
  obtain ⟨u, hu, v, hv, A, hA, F, _, hf⟩ :=
    exists_regular_letter_atField ν p μ hr hR ht hT hU he
  exact ⟨u, hu, v, hv, A, hA, F, hf⟩

/-- A single witness to the tangent suffices. The obtained sensor applies
to every sequence approaching the same tangent. -/
theorem exists_letter (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hr : 0 < r) (hR : r < R) (ht : R < t) (hT : t < T) (hU : T ≤ U) (he : 0 < ε) :
    ∃ u ∈ Set.Icc r R, ∃ v ∈ Set.Icc t T, ∃ (A : Type) (_ : Fintype A) (F : Sensor A),
      Letter ν p μ u v U ε F := by
  have := (tendsto_atField hμ).neBot
  exact exists_letter_atField ν p μ hr hR ht hT hU he

end UniqueCFT.Report
end
