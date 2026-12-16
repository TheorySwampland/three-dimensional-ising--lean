module

public import UniqueCFT.Lattice.Transfer.Sensor
public import UniqueCFT.Lattice.Transfer.Witness
import UniqueCFT.Lattice.Mirror.Limit

/-!
# Local scalar approximation by a single magnetic sensor

Both tests and the signal dimension can depend on the target precision.
Only the signal dimension is fixed while taking the mesh limit.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Transfer

open MeasureTheory Filter Entropy Entropy.Transfer Mixing QFTModel.Ising3D
open scoped Classical Topology

variable {Ω Ξ : Type*} [mΩ : MeasurableSpace Ω] [mΞ : MeasurableSpace Ξ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : Ω → Ξ}
    {ν : CriticalState} {σ : ℕ → Ω → SpinConfiguration}
    {A H : ℕ → Finset Site} {ε δ : ℝ}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem ReportGap.single {I J K : Finset Site} {S : SpinConfiguration → E}
    (h : ReportGap ν K I J S δ) (hi : I ⊆ K) (hj : J ⊆ K) (hs : Reads K S)
    {F G : SpinConfiguration → ℝ} (lf : SpinLocal I F) (lg : SpinLocal J G)
    (hf : ∀ τ, |F τ| ≤ 1) (hg : ∀ τ, |G τ| ≤ 1) :
    |(∫ τ, F τ * G τ ∂ν.val.toMeasure) -
      ∫ τ, G τ * (spinAverage ν K S (readPattern I)).value (S τ)
        (record (R := I) F) ∂ν.val.toMeasure| ≤ δ := by
  let f := record (R := I) F
  let w τ := (spinAverage ν K S (readPattern I)).value (S τ) f
  have lw : SpinLocal K w := fun _ _ he => congrArg
    (fun x => (spinAverage ν K S (readPattern I)).value x f) (hs _ _ he)
  have hu : SpinLocal I (f ∘ readPattern I) :=
    fun τ τ' he => congrArg f (reads_pattern I τ τ' he)
  have he := signed_spin_gap ν hs ((reads_pattern I).mono hi) (lg.mono hj)
    (f := f) (fun _ => hf _)
  have hb := (congrArg abs he).trans_le (h _ _ hu lg (fun _ => hf _) hg)
  have h₁ : Integrable (fun τ => F τ * G τ) ν.val.toMeasure :=
    ((lf.mono hi).mul (lg.mono hj)).integrable ν.val
  have h₂ : Integrable (fun τ => G τ * w τ) ν.val.toMeasure :=
    ((lg.mono hj).mul lw).integrable ν.val
  rw [← integral_sub h₁ h₂]
  have eq (τ) : f (readPattern I τ) = F τ := lf.factor τ
  simp_rw [eq, sub_mul] at hb
  simpa only [w, f, mul_comm (G _)] using hb

theorem Sensor.single (L : Sensor ν σ μ Z A H δ) (hZ : Measurable Z)
    (hσ : ∀ n, MeasurePreserving (σ n) μ ν.val.toMeasure)
    {F G : ℕ → SpinConfiguration → ℝ}
    (lf : ∀ n, SpinLocal (A n) (F n)) (lg : ∀ n, SpinLocal (H n) (G n))
    (hf : ∀ n τ, |F n τ| ≤ 1) (hg : ∀ n τ, |G n τ| ≤ 1) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∃ W : Ω → ℝ, Measurable[MeasurableSpace.comap Z mΞ] W ∧
      (∀ ω, |W ω| ≤ 1) ∧
      |(∫ τ, F n τ * G n τ ∂ν.val.toMeasure) - ∫ ω, G n (σ n ω) * W ω ∂μ| ≤ δ + ε := by
  let B (n : ℕ) (_ : Unit) := Pattern (A n)
  let E' (_ : Unit) := EuclideanSpace ℝ L.κ
  let R : ∀ n, Rule (B n) E' := fun n _ => spinAverage ν (L.K n) (L.S n) (readPattern (A n))
  let f (n : ℕ) (x : Label (B n)) := record (F n) (x ())
  let s (n : ℕ) (τ : SpinConfiguration) (_ : Unit) := L.S n τ
  let y (ω : Ω) (_ : Unit) := L.X ω
  let a (n : ℕ) (τ : SpinConfiguration) (_ : Unit) := readPattern (A n) τ
  let t n := ∫ τ, F n τ * G n τ ∂ν.val.toMeasure
  have ms (n : ℕ) : Measurable (s n) := Measurable.of_eval fun _ => (L.localSignal n).measurable
  have my : Measurable[MeasurableSpace.comap Z mΞ] y := by
    have hX := L.measurable
    let _ := MeasurableSpace.comap Z mΞ
    exact Measurable.of_eval fun _ => hX
  have mt (n : ℕ) : Measurable (G n) := Reads.measurable (lg n)
  have ht : ∀ᶠ n in atTop, |t n - ∫ τ, G n τ *
      Averaging.replace (R n) (f n) [()] (s n τ) (a n τ) ∂ν.val.toMeasure| ≤ δ := by
    filter_upwards [L.reports] with n hn
    simp only [Averaging.replace, f, Function.update_self]
    exact hn.2.2.single hn.1 hn.2.1 (L.localSignal n) (lf n) (lg n) (hf n) (hg n)
  have h := moving_witness hσ R f (fun n _ => hf n _) [()] (by simp) a ms
    (my.mono hZ.comap_le le_rfl) (L.converges.mono fun _ hx _ => hx) mt hg ht he
  filter_upwards [h] with n hn
  obtain ⟨W, hw, hb, h'⟩ := hn
  exact ⟨W ∘ y, hw.measurable.comp my, fun _ => hb _, h'⟩

end UniqueCFT.Transfer
end
