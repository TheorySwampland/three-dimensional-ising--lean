module

public import UniqueCFT.Model.Report.Null.RegionPair
public import UniqueCFT.Model.Report.Null.Coarse
public import UniqueCFT.Lattice.Report.Null.FieldTransport
import Mathlib.Tactic.Positivity

/-! On a stationary coarse step, the ordinary sphere reader of a
reversed word is the dilated reader. Rapid truncation passes from
finite exterior cylinder identities to the full tuple of coordinates. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory MeasureTheory Filter Lift
open _root_.UniqueCFT.Radial (move sumSeries)
open _root_.UniqueCFT.Report.Radial (Step Space Weight)
open scoped Classical RealInnerProductSpace Topology

variable {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ} {μ : FieldLaw}
    {P : Protocol ν p} {n : ℕ} {w : Weight} {a : P.menu.A}
    {s : ℕ → ℕ} {W : ∀ j, Allowed P (s j)} {Y : ∀ j, Allowed P (s j*n)}
    {D : Step P n w a} {u : Space P.menu.A}
    [MeasurableSpace P.menu.A] [MeasurableSingletonClass P.menu.A]
    [TopologicalSpace P.menu.A] [DiscreteTopology P.menu.A]
    {K : Kernel P.menu.A} {R Δ : ℝ}

omit [MeasurableSpace P.menu.A] [MeasurableSingletonClass P.menu.A] in
theorem coarse_gap (hi : u ∈ D.inputs) (f : ↥(localized P.menu.A)) (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, ∀ x, (1+(k:ℝ))^d *
      |(coarse hi f).val x - D.reverse u (truncation (fun j => slice a j f) k) x| ≤ C := by
  let _ : Nonempty P.menu.A := ⟨a⟩
  obtain ⟨b,hs,hb⟩ := slice_bound a f
  let C := 41^d * ∑' j : ℕ, (1+(j:ℝ))^d * b j
  have hp (j) : 0 ≤ b j := (abs_nonneg _).trans (hb j (fun _ => a))
  have hC : 0 ≤ C := mul_nonneg (by positivity)
    (tsum_nonneg fun j => mul_nonneg (by positivity) (hp j))
  refine ⟨C,hC,fun k x => ?_⟩
  have hq : 0 < (1+(k:ℝ))^d := by positivity
  rw [coarse_apply,←Real.dist_eq,←le_div_iff₀' hq]
  refine Step.full_gap hi (localized_continuous f.property)
    (truncation_reads (fun j => slice_reads a j f) k).continuous (fun y => ?_) x
  rw [le_div_iff₀' hq]
  have he := rapid_tail hb hs d k y
  rw [(slice_sum a f y).tsum_eq] at he
  exact he

theorem coarse_of_word (hμ : IsSubsequentialScalingLimit ν p mesh μ) (hcf : IsConformalField μ Δ)
    (h : Fixed P D.slot μ n D.positive Δ K) (hL : Local K R) (hr : R < 1/2)
    (hm : Mixed s W μ K) (hstep : ∀ j, D.Realized (W j) (Y j))
    (hu : Tendsto (fun j => (W j).radial w a) atTop (𝓝 u)) (hi : u ∈ D.inputs)
    (hw : ∀ (k : ℕ) (φ : (Site → P.menu.A) → ℝ), Reads (box k) φ →
      ∀ (O : Finset Site), Disjoint O (box k) → ∀ x,
      (∫ y in Report.record O x, D.reverse u φ y ∂table μ hL) =
        ∫ X, move hcf.1 (Real.log (n:ℝ)) (readField μ hL a (box k) φ) X *
          Lift.record K O x X ∂μ.toMeasure)
    (e : ℝ) (f : ↥(localized P.menu.A)) :
    radialRead hμ hcf hL hr a e (coarse hi f) =
      Real.exp (-Real.log (n:ℝ)*e) • radialRead hμ hcf hL hr a e f := by
  let _ : Nonempty P.menu.A := ⟨a⟩
  have ht : 0 ≤ Real.log (n:ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr D.positive)
  let v := shrink hcf.1 ht (layers μ hL hr a f)
  let F := fun k => D.reverse u (truncation (fun j => slice a j f) k)
  have hf (k) : Continuous (F k) := hm.reverse_full_continuous hL hstep hu
    (truncation_reads (fun j => slice_reads a j f) k).continuous
  refine (pair_coordinate hμ hcf h hL hr a (coarse hi f) v ?_ e).trans
    (shrink_read hμ hcf ht hL hr a f e)
  refine pair_of_exterior h hL a (coarse hi f) v F hf (coarse_gap hi f) ?_
  intro k O ho x
  unfold v
  rw [shrink_partial]
  exact hw k _ (truncation_reads (fun j => slice_reads a j f) k) O ho x

end UniqueCFT.Report.Null
end
