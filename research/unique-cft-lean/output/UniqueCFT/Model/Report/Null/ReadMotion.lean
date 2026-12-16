module

public import UniqueCFT.Model.Report.Null.Reweight
public import UniqueCFT.Lattice.Report.Null.Resampling.Relabel
import Mathlib.Tactic.Positivity

/-! Changing the outside letter in a finite table average does not change
its limit. This permits simultaneous permutations of the observed letters
and of the sites before taking the radial coordinate. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory MeasureTheory Filter Lift
open _root_.UniqueCFT.Radial (Ambient bounded_rapid)
open scoped Classical Topology

variable {A : Type} [Fintype A] {K : Kernel A} {R Δ : ℝ}
    {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ} {μ : FieldLaw}
    (hμ : IsSubsequentialScalingLimit ν p mesh μ) (hcf : IsConformalField μ Δ)
    (hL : Local K R) (hr : R < 1/2) (a : A)

private theorem readField_anchor (b : A) {S : Finset Site} {f : (Site → A) → ℝ}
    (hf : Reads S f) : readField μ hL b S f = readField μ hL a S f := by
  let _ : MeasurableSpace A := ⊤
  apply Lp.ext
  filter_upwards [readField_ae μ hL b S f,readField_ae μ hL a S f] with X hb ha
  rw [hb,ha,reading_integral K b hf,reading_integral K a hf]

theorem readField_tendsto (b : A) (F : ↥(localized A)) :
    Tendsto (fun k => readField μ hL b (box k) F.val) atTop (𝓝 (read hμ hcf hL hr a F).val) := by
  let f := fun j => slice a j F
  let P := fun k => readField μ hL b (box k) (truncation f k)
  have ht : Tendsto P atTop (𝓝 (read hμ hcf hL hr a F).val) := by
    have hu : Tendsto (fun k : ℕ => k/40) atTop atTop := by
      refine tendsto_atTop.2 fun j => ?_
      filter_upwards [eventually_ge_atTop (40*j)] with k hk
      omega
    refine (((bounded_rapid (layers μ hL hr a F).property).sum.hasSum.tendsto_sum_nat).comp
      hu).congr fun k => ?_
    rw [Function.comp_apply,show P k = _ from field_partial μ hL b f (fun j => slice_reads a j F) k]
    exact Finset.sum_congr rfl fun j _ =>
      (readField_anchor hL a b (slice_reads a j F)).symm
  obtain ⟨B,hs,hb⟩ := slice_bound a F
  let C := 41^1 * ∑' j : ℕ, (1+(j:ℝ))^1 * B j
  have hi : Tendsto (fun k : ℕ => 1 + (k:ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_left zero_le_one)
      (tendsto_natCast_atTop_atTop (R := ℝ))
  have hd : Tendsto (fun k => readField μ hL b (box k) F.val - P k) atTop (𝓝 0) := by
    rw [tendsto_iff_dist_tendsto_zero]
    simp only [dist_zero_right]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_)
      ((tendsto_const_nhds (x := C)).div_atTop hi)
    change ‖readLinear μ hL b (box k) F.val - readLinear μ hL b (box k) (truncation f k)‖ ≤ _
    rw [← map_sub]
    refine readField_norm μ hL b _ (fun x => ?_)
    have he := rapid_tail hb hs 1 k x
    rw [(slice_sum a F x).tsum_eq,pow_one] at he
    exact (le_div_iff₀' (by positivity)).mpr he
  simpa only [sub_add_cancel,zero_add] using hd.add ht

theorem read_relabel (r : Relabel A) (u : TemperedField → TemperedField)
    (T : Ambient μ →ₗᵢ[ℝ] Ambient μ) (hp : MeasurePreserving u μ.toMeasure μ.toMeasure)
    (hT : ∀ x : Ambient μ, T x =ᵐ[μ.toMeasure] x ∘ u)
    (hK : ∀ (x : Site → A) (k : ℕ), ∀ᵐ X ∂μ.toMeasure,
      Lift.record K (box k) (r.table x) (u X) = Lift.record K (box k) x X)
    (F : ↥(localized A)) :
    T (read hμ hcf hL hr a F).val = (read hμ hcf hL hr a (r.reading F)).val := by
  apply tendsto_nhds_unique (T.continuous.continuousAt.tendsto.comp
    (readField_tendsto hμ hcf hL hr a (r.letter a) F))
  refine (readField_tendsto hμ hcf hL hr a a (r.reading F)).congr fun k => ?_
  rw [Function.comp_apply]
  apply Lp.ext
  have hrk : ∀ᵐ X ∂μ.toMeasure, ∀ z : ↥(box k) → A,
      Lift.record K (box k) (r.table (Update.fill (box k) a z)) (u X) =
        Lift.record K (box k) (Update.fill (box k) a z) X :=
    ae_all_iff.mpr fun z => hK _ k
  filter_upwards [hT (readField μ hL (r.letter a) (box k) F.val),
    hp.quasiMeasurePreserving.ae_eq_comp (readField_ae μ hL (r.letter a) (box k) F.val),
    readField_ae μ hL a (box k) (r.reading F).val,hrk] with X hX h' he hk
  rw [he,hX,h',Function.comp_apply,reading,reading]
  refine Fintype.sum_equiv (r.word k) _ _ fun z => ?_
  have hu (b : A) (v : ↥(box k) → A) : Update.fill (box k) b v =
      Instrument.overwrite (box k) (fun _ => b) v := by
    funext i
    by_cases hi : i ∈ box k <;> simp [Update.fill,Instrument.overwrite,hi]
  have hh : Update.fill (box k) (r.letter a) (r.word k z) =
      r.table (Update.fill (box k) a z) := by
    rw [hu,hu]
    exact r.overwrite_table (fun _ => a) z
  rw [hh,hk,r.reading_apply]

end UniqueCFT.Report.Null
end
