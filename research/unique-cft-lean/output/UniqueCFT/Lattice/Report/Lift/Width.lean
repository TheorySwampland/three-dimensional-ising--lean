module

public import UniqueCFT.Lattice.Report.Lift.Definition
public import UniqueCFT.Limit.OrbitRatio
public import UniqueCFT.Lattice.Even.Alignment
import NonzeroQFT.Magnetization
import IsingI.Compose
import IsingI.Moments
import Mathlib.Tactic.FieldSimp

/-! Adjacent physical unit changes along an integer-width realization.
The fine and coarse field use the same spins. Their normalization ratio
is computed only along the given tangent. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Lift

open Filter MeasureTheory QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit (continuous_rawMagnetization)
open scoped Classical Topology BoundedContinuousFunction

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {μ : FieldLaw} {Δ : ℝ} {a : ℕ → ℝ} {s : ℕ → ℕ} {n : ℕ}

def lattice (ν : CriticalState) (p : NormalizationTest) (s : ℕ) :=
  normalizedMagnetization ν p (s:ℝ)⁻¹

theorem lattice_continuous (ν : CriticalState) (p : NormalizationTest) {s : ℕ} (h : 0 < s) :
    Continuous (lattice ν p s) :=
  (continuous_const_smul _).comp (continuous_rawMagnetization (inv_pos.mpr (Nat.cast_pos.mpr h)))

structure Width (ν : CriticalState) (p : NormalizationTest) (μ : FieldLaw) (s : ℕ → ℕ) : Prop where
  pos : ∀ j, 0 < s j
  late : Tendsto s atTop atTop
  field : IsSubsequentialScalingLimit ν p (fun j => (s j:ℝ)⁻¹) μ

theorem exists_width (h : IsSubsequentialScalingLimit ν p a μ) :
    ∃ s, Width ν p μ s := by
  obtain ⟨s,hp,_,hl,hs⟩ := Sampling.aligned_mesh h (show 0 < (1:ℕ) by decide)
  exact ⟨s,hp,hl,hs⟩

def change (ν : CriticalState) (p : NormalizationTest) (n s : ℕ) :=
  (n:ℝ)^3 / (normalization ν p (s:ℝ)⁻¹ / normalization ν p ((s*n:ℕ):ℝ)⁻¹)

def enlarge (n : ℕ) (hn : 0 < n) (c : ℝ) (X : TemperedField) : TemperedField :=
  c • X.comp (dilateTest n (Nat.cast_pos.mpr hn))

theorem enlarge_continuous (n : ℕ) (hn : 0 < n) :
    Continuous (fun x : TemperedField × ℝ => enlarge n hn x.2 x.1) :=
  continuous_snd.smul ((IsingI.continuous_comp_right _).comp continuous_fst)

theorem fine_continuous (n : ℕ) (hn : 0 < n) (Δ : ℝ) : Continuous (fine n hn Δ) :=
  (continuous_const_smul _).comp (IsingI.continuous_comp_right _)

theorem fine_preserving (h : IsScaleCovariant μ Δ) (hn : 0 < n) :
    MeasurePreserving (fine n hn Δ) μ.toMeasure μ.toMeasure := by
  have hp : (0:ℝ) < n := Nat.cast_pos.mpr hn
  let T := fun X : TemperedField => X.comp (dilateTest n hp)
  have he := congrArg ProbabilityMeasure.toMeasure (scale_covariant_map h hp)
  rw [ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_map] at he
  refine ⟨(fine_continuous _ hn _).measurable,?_⟩
  change Measure.map ((fun X => (n:ℝ)^(3-Δ) • X) ∘ T) μ.toMeasure = _
  rw [← Measure.map_map (continuous_const_smul _).measurable
    (IsingI.continuous_comp_right _).measurable,he,
    Measure.map_map (continuous_const_smul _).measurable (continuous_const_smul _).measurable]
  have hi : (fun X : TemperedField => (n:ℝ)^(3-Δ) • X) ∘
      (fun X => (n:ℝ)^(Δ-3) • X) = id := by
    funext X
    simp only [Function.comp_apply,smul_smul,← Real.rpow_add hp,sub_add_sub_cancel,sub_self,
      Real.rpow_zero,one_smul,id_eq]
  rw [hi,Measure.map_id]

namespace Width

variable (w : Width ν p μ s)

include w

theorem next (hs : IsScaleCovariant μ Δ) (hn : 0 < n) :
    Width ν p μ (fun j => s j*n) := by
  have hp : 0 < (n:ℝ)⁻¹ := by positivity
  refine ⟨fun j => Nat.mul_pos (w.pos j) hn,
    tendsto_atTop_mono (fun j => Nat.le_mul_of_pos_right _ hn) w.late,?_⟩
  have hh := transport_fixed w.field (r := fun _ => (n:ℝ)⁻¹) (fun _ => hp) hp
    tendsto_const_nhds hs
  simpa only [Nat.cast_mul,mul_inv,mul_comm (n:ℝ)⁻¹] using hh

theorem change_limit (hs : IsScaleCovariant μ Δ) (hn : 0 < n) :
    Tendsto (fun j => change ν p n (s j)) atTop (𝓝 ((n:ℝ)^(3-Δ))) := by
  have hp : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hw := (w.next hs hn).field
  have ht := (tangent_ratio_limit hw hp).2
  rw [tangentRatio_eq_rpow hw hs hp] at ht
  have he (j : ℕ) : (n:ℝ)*((s j*n:ℕ):ℝ)⁻¹ = (s j:ℝ)⁻¹ := by
    rw [Nat.cast_mul,mul_inv,mul_left_comm,mul_inv_cancel₀ hp.ne',mul_one]
  simp only [he] at ht
  rw [Real.rpow_sub hp,Real.rpow_ofNat]
  exact tendsto_const_nhds.div ht (Real.rpow_pos_of_pos hp _).ne'

theorem enlarge_lattice (hs : IsScaleCovariant μ Δ) (hn : 0 < n) :
    ∀ᶠ j in atTop, ∀ σ,
      enlarge n hn (change ν p n (s j)) (lattice ν p (s j*n) σ) = lattice ν p (s j) σ := by
  have hp : (0:ℝ) < n := Nat.cast_pos.mpr hn
  filter_upwards [IsingI.eventually_normalization_pos ν p w.field.1,
    IsingI.eventually_normalization_pos ν p (w.next hs hn).field.1] with j hf hc σ
  have he : (n:ℝ)*((s j*n:ℕ):ℝ)⁻¹ = (s j:ℝ)⁻¹ := by
    rw [Nat.cast_mul,mul_inv,mul_left_comm,mul_inv_cancel₀ hp.ne',mul_one]
  have h := normalizedMagnetization_dilate ν p ((w.next hs hn).field.1.1 j) hp
    (by rw [he]; exact hf) σ
  rw [he] at h
  rw [enlarge,lattice,lattice,h,smul_smul,change]
  have h₁ : 0 < normalization ν p (s j:ℝ)⁻¹ := hf
  have h₂ : 0 < normalization ν p ((s j*n:ℕ):ℝ)⁻¹ := hc
  rw [div_mul_div_cancel₀ (by positivity),div_self (by positivity),one_smul]

end Width

end UniqueCFT.Report.Lift
end
