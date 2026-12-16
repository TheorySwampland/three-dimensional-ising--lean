module

public import UniqueCFT.Lattice.Report.ObservedRow
import NonzeroQFT.Magnetization
import NonzeroQFT.SelectionSupport
import Mathlib.Tactic.Linarith

/-! A fixed randomized observation of the continuum magnetic field.
Each output probability is bounded and continuous. Its actual spin
realization at positive mesh needs only the lattice sites touched by
the finitely many compact windows. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open MeasureTheory QFTInfra.Foundation QFTModel.Ising3D Filter
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (continuous_rawMagnetization rawMagnetization_apply_eq_tsum exists_box_of_hasCompactSupport)
open scoped Classical Topology BoundedContinuousFunction

/-- A positive finite report on the normalized field. -/
structure Sensor (A : Type*) [Fintype A] where
  read : TemperedField → Law A
  continuous : ∀ a, Continuous (fun ω => (read ω).mass a)

namespace Sensor

variable {A B : Type*} [Fintype A] [Fintype B]
  (F : Sensor A) (G : Sensor B) (μ : FieldLaw)

theorem integrable (a : A) : Integrable (fun ω => (F.read ω).mass a) μ.toMeasure :=
  (integrable_const (1 : ℝ)).mono' (F.continuous a).measurable.aestronglyMeasurable
    (.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_pos ((F.read ω).positive a)]
      exact (F.read ω).le_one a)

/-- The probabilities are strictly positive at all field laws, including
all subsequential limits of the normalized lattice magnetization. -/
def law : Law A where
  mass a := ∫ ω, (F.read ω).mass a ∂μ.toMeasure
  positive a := by
    have hs : Function.support (fun ω => (F.read ω).mass a) = Set.univ :=
      Set.eq_univ_of_forall fun ω => ((F.read ω).positive a).ne'
    rw [integral_pos_iff_support_of_nonneg (fun ω => ((F.read ω).positive a).le)
      (F.integrable μ a), hs, measure_univ]
    exact zero_lt_one
  total := by
    rw [← integral_finsetSum Finset.univ (fun a _ => F.integrable μ a)]
    simp [Law.total]

theorem continuous_mass (a : A) : Continuous (fun μ => (F.law μ).mass a) := by
  let f : TemperedField →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
    ⟨fun ω => (F.read ω).mass a, F.continuous a⟩ 1 (by
      intro ω η
      change dist ((F.read ω).mass a) ((F.read η).mass a) ≤ 1
      rw [Real.dist_eq, abs_le]
      constructor <;> linarith only [(F.read ω).positive a, (F.read η).positive a,
        (F.read ω).le_one a, (F.read η).le_one a])
  exact ProbabilityMeasure.continuous_integral_boundedContinuousFunction f

def together : Sensor (A × B) where
  read ω := (F.read ω).pair (G.read ω)
  continuous z := (F.continuous z.1).mul (G.continuous z.2)

variable (ν : CriticalState) (p : NormalizationTest) {s : Finset Site} {a : ℝ}

/-- Agreement of all the probabilities on a spin cylinder. -/
def Supported (a : ℝ) (s : Finset Site) : Prop :=
  ∀ σ τ, (∀ z ∈ s, σ z = τ z) →
    F.read (normalizedMagnetization ν p a σ) = F.read (normalizedMagnetization ν p a τ)

def rule (a : ℝ) (s : Finset Site) (x : Entropy.Pattern s) : Law A :=
  F.read (normalizedMagnetization ν p a (Mixing.extendSpin s x))

theorem rule_eq (h : F.Supported ν p a s) (σ : SpinConfiguration) :
    F.rule ν p a s (Entropy.readPattern s σ) = F.read (normalizedMagnetization ν p a σ) :=
  h _ _ fun z hz => by simp only [Mixing.extendSpin, dite_eq_left hz, Entropy.readPattern]

theorem law_of_kernel (K : Instrument A) (ha : 0 < a)
    (h : ∀ σ, K.kernel σ = F.read (normalizedMagnetization ν p a σ)) :
    K.law ν.val = F.law (normalizedFieldLaw ν p a) := by
  ext u
  have hc : Continuous (normalizedMagnetization ν p a) :=
    (continuous_const_smul _).comp (continuous_rawMagnetization ha)
  simp only [Instrument.law, law, normalizedFieldLaw, ProbabilityMeasure.toMeasure_map, h]
  exact (integral_map hc.measurable.aemeasurable
    (F.continuous u).measurable.aestronglyMeasurable).symm

theorem law_rule (ha : 0 < a) (h : F.Supported ν p a s) :
    (Instrument.onPattern (F.rule ν p a s)).law ν.val = F.law (normalizedFieldLaw ν p a) :=
  F.law_of_kernel ν p _ ha (F.rule_eq ν p h)

theorem law_together_rule {t : Finset Site} (ha : 0 < a)
    (hf : F.Supported ν p a s) (hg : G.Supported ν p a t) :
    ((Instrument.onPattern (F.rule ν p a s)).together
      (Instrument.onPattern (G.rule ν p a t))).law ν.val =
      (F.together G).law (normalizedFieldLaw ν p a) := by
  apply (F.together G).law_of_kernel ν p _ ha
  intro σ
  exact congrArg₂ Law.pair (F.rule_eq ν p hf σ) (G.rule_eq ν p hg σ)

end Sensor
end UniqueCFT.Report
end
