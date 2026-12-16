module

public import UniqueCFT.Lattice.Report.Collar.Pair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! One-scale comparison of the complete microscopic density vector
with a varying smooth function of a pair of signals. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Collar

open MeasureTheory Entropy Mixing
open Entropy.Transfer (pair triple)
open ConstructiveQFT.Model.Ising3D.ScalingLimit

open ProbabilityTheory UniqueCFT.Transfer
open Entropy.Transfer (Averaging)
open Observation

variable {ν : CriticalState} {A B S T : Finset Site} {E F : Type*}
    {d : E → E → ℝ} {e : F → F → ℝ}
    {R : Averaging (Pattern A) E d} {Q : Averaging (Pattern B) F e}
    {s : SpinConfiguration → E} {t : SpinConfiguration → F} {ε δ : ℝ}
open Entropy.Transfer (Draw density integral_test row_pair col_pair)
open scoped RealInnerProductSpace

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

variable (D : Draw μ (pair ν.val S T))

def vector (D : Draw μ (pair ν.val S T)) : Lp ℝ 2 μ :=
  D.lift (density (pair ν.val S T))

lemma vector_inner (g : Pattern S → Pattern T → ℝ) :
    ⟪vector (ν := ν) D, D.lift g⟫ =
      ∫ σ, g (readPattern S σ) (readPattern T σ) ∂ν.val.toMeasure := by
  rw [integral_test ν.val S T g]
  exact D.inner_density (Entropy.Transfer.pair_nonneg ν.val) g

lemma vector_norm_sq :
    ‖vector (ν := ν) D‖^2 = microscopicEnergy ν S T := by
  rw [← real_inner_self_eq_norm_sq, microscopicEnergy_eq ν S T]
  exact (vector_inner (ν := ν) D (density (pair ν.val S T))).trans
    (integral_congr_ae (ae_of_all _ fun _ => density_pair ν _ _))

lemma lift_norm_sq (g : Pattern S → Pattern T → ℝ) :
    ‖D.lift g‖^2 =
      ((microscopic ν S).pair (microscopic ν T)).energy (fun z => g z.1 z.2) := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, Law.energy, Law.pair_mean]
  refine Eq.trans ?_ (Law.mean_comm _ _ (fun x y => g x y ^ 2)).symm
  refine Eq.trans ?_ (show (∫ ω, g (D.left ω) (D.right ω) ^ 2 ∂μ) =
    (microscopic ν T).mean (fun y => (microscopic ν S).mean (fun x => g x y ^ 2)) from ?_)
  · apply integral_congr_ae
    filter_upwards [D.lift_ae g] with ω hw
    simp only [hw, Real.inner_apply, sq]
  rw [D.integral (fun a b => g a b ^ 2)]
  simp only [row_pair, col_pair]
  rfl

def feature (D : Draw μ (pair ν.val S T)) (s : SpinConfiguration → E)
    (t : SpinConfiguration → F) (g : E → F → ℝ) : Lp ℝ 2 μ :=
  D.lift fun a b => signalPair S T s t g (a,b)

lemma vector_feature (hs : UniqueCFT.Transfer.Reads S s)
    (ht : UniqueCFT.Transfer.Reads T t) (g : E → F → ℝ) :
    ⟪vector (ν := ν) D, feature (ν := ν) D s t g⟫ =
      ∫ σ, g (s σ) (t σ) ∂ν.val.toMeasure := by
  rw [feature, vector_inner (ν := ν) D]
  simp only [signalPair, hs.record_eq, ht.record_eq]

lemma feature_norm_sq (s : SpinConfiguration → E) (t : SpinConfiguration → F)
    (g : E → F → ℝ) :
    ‖feature (ν := ν) D s t g‖^2 =
      ((microscopic ν S).pair (microscopic ν T)).energy (signalPair S T s t g) :=
  lift_norm_sq (ν := ν) D _

/-- A bounded test on the smaller records becomes a smooth function of
the two signals. The scalar C rescales the unit test to the true density. -/
theorem Channel.dist_sq (h : Channel ν A S T R s ε) (k : Channel ν B T S Q t δ)
    {C : ℝ} (hc : 0 < C) {f : Pattern A → Pattern B → ℝ}
    (hf : ∀ a b, |f a b| ≤ 1)
    (he : ∀ a b, C * f a b = Report.kernel ν A B (a,b)) :
    dist (vector (ν := ν) D)
      (C • feature (ν := ν) D s t (smoothPair R Q f)) ^ 2 ≤
        microscopicEnergy ν S T - microscopicEnergy ν A B + 2*C*(ε+δ) := by
  have h₁ := mul_le_mul_of_nonneg_left (h.square_pair k hf) (sq_nonneg C)
  have h₂ := mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) (h.replace_pair k hf)) hc.le
  have ha : C ^ 2 * ((microscopic ν A).pair (microscopic ν B)).energy
      (fun z => f z.1 z.2) = microscopicEnergy ν A B := by
    rw [Law.energy, ← Law.mean_const_mul]
    exact congrArg (Law.mean _) (funext fun z => by rw [← mul_pow, he])
  rw [ha, ← feature_norm_sq (ν := ν) D] at h₁
  rw [mul_sub, ← integral_const_mul] at h₂
  simp_rw [he] at h₂
  rw [← microscopicEnergy_eq ν A B, ← vector_feature (ν := ν) D h.reads k.reads] at h₂
  rw [dist_eq_norm, norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
    abs_of_pos hc, mul_pow, vector_norm_sq (ν := ν) D]
  linarith only [h₁, h₂]

end UniqueCFT.Report.Collar
end
