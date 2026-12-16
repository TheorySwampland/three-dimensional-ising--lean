module

public import UniqueCFT.Model.Report.Null.Bridge
public import UniqueCFT.Lattice.Report.Null.Move

/-! Pulling a magnetic series inward preserves its support and
essential bounds. The finite alphabet truncations give exactly the
finite partial sums of this pulled-back series. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory MeasureTheory Filter Lift
open _root_.UniqueCFT.Radial (Ambient boundedSeries bounded_rapid sumSeries localSpace_mono
  move_inside move move_ae sample_preserving packetRadius_pos reading_spec)
open scoped Classical RealInnerProductSpace

variable {μ : FieldLaw} {R Δ t : ℝ} {A : Type} [Fintype A] {K : Kernel A}
    {S T : Finset Site} {f : (Site → A) → ℝ}

theorem field_extend (μ : FieldLaw) (hL : Local K R) (a : A)
    (hst : S ⊆ T) (hf : Reads S f) : readField μ hL a T f = readField μ hL a S f := by
  apply Lp.ext
  filter_upwards [readField_ae μ hL a T f,readField_ae μ hL a S f] with X ht hs
  rw [ht,hs,reading_eq_of_subset K a hst hf]

theorem field_partial (μ : FieldLaw) (hL : Local K R) (a : A)
    (f : ℕ → (Site → A) → ℝ) (hf : ∀ j, Reads (box j) (f j)) (k : ℕ) :
    readField μ hL a (box k) (truncation f k) =
      ∑ j ∈ Finset.range (k/40), readField μ hL a (box j) (f j) := by
  have he : truncation f k = ∑ j ∈ Finset.range (k/40),f j := by
    funext x
    rw [Finset.sum_apply]
    rfl
  rw [he]
  change readLinear μ hL a (box k) _ = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun j hj => field_extend μ hL a (box_included hj) (hf j)

def shrink (hs : IsScaleCovariant μ Δ) (ht : 0 ≤ t)
    (u : boundedSeries μ) : boundedSeries μ :=
  ⟨fun j => move hs t (u.val j),by
    obtain ⟨hu,b,hb,hsu⟩ := u.property
    refine ⟨fun j => ?_,b,fun j => ?_,hsu⟩
    · refine localSpace_mono μ ?_ (move_inside hs (hu j) t)
      exact fun _ hx => lt_of_lt_of_le hx (mul_le_of_le_one_left (packetRadius_pos j).le
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)))
    · filter_upwards [move_ae hs t (u.val j),(sample_preserving hs t).quasiMeasurePreserving.ae
        (hb j)] with X hX h'
      rw [hX]
      exact h'⟩

theorem shrink_sum (hs : IsScaleCovariant μ Δ) (ht : 0 ≤ t) (u : boundedSeries μ) :
    (∑' j, (shrink hs ht u).val j) = move hs t (∑' j, u.val j) :=
  ((move hs t).toContinuousLinearMap.map_tsum (bounded_rapid u.property).sum).symm

theorem shrink_partial (hs : IsScaleCovariant μ Δ) (ht : 0 ≤ t) (hL : Local K R)
    (hr : R < 1/2) (a : A) (f : ↥(localized A)) (k : ℕ) :
    (∑ j ∈ Finset.range (k/40), (shrink hs ht (layers μ hL hr a f)).val j) =
      move hs t (readField μ hL a (box k) (truncation (fun j => slice a j f) k)) := by
  rw [field_partial μ hL a _ (fun j => slice_reads a j f),map_sum]
  rfl

variable {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ}

theorem shrink_read (hμ : IsSubsequentialScalingLimit ν p mesh μ)
    (hcf : IsConformalField μ Δ) (ht : 0 ≤ t) (hL : Local K R)
    (hr : R < 1/2) (a : A) (f : ↥(localized A)) (e : ℝ) :
    _root_.UniqueCFT.Radial.reading hcf.1 e
      (sumSeries hμ hcf (shrink hcf.1 ht (layers μ hL hr a f))) =
      Real.exp (-t*e) • radialRead hμ hcf hL hr a e f := by
  apply Subtype.ext
  have ht' := reading_spec hcf.1 e (sumSeries hμ hcf (shrink hcf.1 ht (layers μ hL hr a f)))
  rw [_root_.UniqueCFT.Radial.sumSeries_apply,shrink_sum] at ht'
  exact ht'.unique ((reading_spec hcf.1 e (read hμ hcf hL hr a f)).scale t)

end UniqueCFT.Report.Null
end
