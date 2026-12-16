module

public import UniqueCFT.Lattice.Planar.Mixed.Tail

/-! The empty quantum side. An operator commuting with the full
classical record is itself a bounded multiplication operator. Testing
open quantum updates restricts its symbol to the complementary record. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar

open MeasureTheory Coupling Narrow Set PulseWord.Algebra
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {μ : FieldLaw} {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    {V W : Set ℂ} {T : Op (Space globalGerm μ.toMeasure)}

theorem mul_diagonal {g : TemperedField → ℂ}
    (hg : AEStronglyMeasurable[globalGerm] g μ.toMeasure)
    (hb : ∃ K : ℝ, ∀ᵐ ω ∂μ.toMeasure, ‖g ω‖ ≤ K)
    (hv : AEStronglyMeasurable[localGerm V] g μ.toMeasure) :
    mul globalGerm μ.toMeasure g hg hb ∈ diagonal μ V := by
  let x : RecordBound μ.toMeasure globalGerm (fun z => (g z).re) :=
    ⟨hg.re,hb.choose,hb.choose_spec.mono fun _ hx => (Complex.abs_re_le_norm _).trans hx⟩
  let y : RecordBound μ.toMeasure globalGerm (fun z => (g z).im) :=
    ⟨hg.im,hb.choose,hb.choose_spec.mono fun _ hx => (Complex.abs_im_le_norm _).trans hx⟩
  have he : mul globalGerm μ.toMeasure g hg hb = x.op + Complex.I • y.op := by
    apply operator_ext
    intro z
    filter_upwards [mul_ae _ _ _ hg hb z,x.op_ae z,y.op_ae z,
      Lp.coeFn_add (x.op z).val (Complex.I • (y.op z).val),
      Lp.coeFn_smul Complex.I (y.op z).val] with ω h h₁ h₂ h₃ h₄
    refine h.trans (Eq.trans ?_ h₃.symm)
    rw [Pi.add_apply,h₄,Pi.smul_apply,smul_eq_mul,h₁,h₂,← mul_assoc,
      mul_comm Complex.I,← add_mul,Complex.re_add_im]
  rw [he]
  exact add_mem (reading_diagonal V ⟨_,x,hv.re,rfl⟩)
    ((diagonal μ V).toStarSubalgebra.smul_mem (reading_diagonal V ⟨_,y,hv.im,rfl⟩) _)

theorem mul_of_global (ht : T ∈ (diagonal μ univ).commutant) :
    ∃ (g : TemperedField → ℂ) (hg : AEStronglyMeasurable[globalGerm] g μ.toMeasure)
      (hb : ∃ K : ℝ, ∀ᵐ z ∂μ.toMeasure, ‖g z‖ ≤ K), T = mul globalGerm μ.toMeasure g hg hb := by
  let e := vacuum globalGerm μ.toMeasure
  let g : TemperedField → ℂ := (T e).val
  have hg : AEStronglyMeasurable[globalGerm] g μ.toMeasure := lpMeas.aestronglyMeasurable (T e)
  have hv : ∀ Y ∈ readings globalGerm globalGerm μ.toMeasure, Commute Y T :=
    fun _ hY => VonNeumannAlgebra.mem_commutant_iff.mp ht _ (reading_diagonal univ hY)
  have hb : ∃ K : ℝ, ∀ᵐ z ∂μ.toMeasure, ‖g z‖ ≤ K :=
    ⟨_,vacuum_bound_of_commutes le_rfl hv hg⟩
  have he : T e = mul globalGerm μ.toMeasure g hg hb e := by
    apply eq_of_ae
    filter_upwards [mul_ae _ _ _ hg hb e,vacuum_ae globalGerm μ.toMeasure] with z hz hz'
    exact (hz.trans (by rw [show e.val z = 1 from hz',mul_one])).symm
  exact ⟨g,hg,hb,ContinuousLinearMap.ext fun z => eq_on_record_of_commutes le_rfl hv
    (mul_commutes_readings hg hb) he (lpMeas.aestronglyMeasurable z)⟩

theorem Records.mixed_empty (D : Records μ) (hμ : IsSubsequentialScalingLimit ν p a μ)
    (h : PlanePartition ∅ W V) : (D.mixed V W).commutant ≤ diagonal μ Vᶜ := by
  intro T hT
  have h₀ := D.diagonal_complement hμ h.swap
  rw [compl_empty] at h₀
  obtain ⟨g,hg,hb,rfl⟩ := mul_of_global (μ := μ) (anti h₀ hT)
  refine mul_diagonal hg hb (D.ignore_open hμ hg hb ?_ h.right h.right_curve)
  intro j hj
  exact (D.correction j).measurable_of_commutes
    (VonNeumannAlgebra.mem_commutant_iff.mp hT _ (le_join_left _ _
      (D.update_mem (i := j) hj)))

end UniqueCFT.Entropy.Planar
end
