module

public import UniqueCFT.Lattice.Report.Collar.Reconstruction
public import UniqueCFT.Lattice.Report.SpinLoss
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The observed density is the orthogonal prediction of the microscopic
likelihood ratio. Its mean-square error under the independent marginals
and private coins is paid for by the L¹ reconstruction error. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Collar

open MeasureTheory Entropy Mixing
open Entropy.Transfer (pair triple)
open ConstructiveQFT.Model.Ising3D.ScalingLimit

open Instrument

variable {X Y : Type*} [Fintype X] [Fintype Y]

private lemma square_identity (p : Law X) (T : X → Law Y) (W : X → ℝ) :
    p.mean (fun x => (T x).mean (fun y => (W x - p.prediction T W y) ^ 2)) =
      p.energy W - (p.bind T).energy (p.prediction T W) := by
  let K := p.prediction T W
  have he (x : X) (y : Y) :
      (W x - K y) ^ 2 = W x ^ 2 + K y ^ 2 - 2 * (K y * W x) := by ring
  change p.mean (fun x => (T x).mean (fun y => (W x - K y) ^ 2)) = _
  simp only [he, Law.mean_sub, Law.mean_add, Law.mean_const, Law.mean_const_mul,
    Law.mean_mul_const]
  have hx : p.mean (fun x => (T x).mean (fun y => K y ^ 2)) = (p.bind T).energy K :=
    (p.bind_mean T _).symm
  rw [hx]
  change p.energy W + (p.bind T).energy K - 2 * p.mean (fun x => (T x).mean K * W x) =
    p.energy W - (p.bind T).energy K
  have hk : (p.bind T).energy K = p.mean (fun x => (T x).mean K * W x) :=
    p.energy_prediction T W
  linarith only [hk]

private lemma energy_le_L1 (p : Law X) (T : X → Law Y) (W : X → ℝ)
    {C : ℝ} (hc : ∀ x, |W x| ≤ C) :
    p.energy W - (p.bind T).energy (p.prediction T W) ≤
      C * p.mean (fun x => |W x - (T x).mean (p.prediction T W)|) := by
  rw [Law.energy_prediction, Law.energy, ← Law.mean_sub, ← Law.mean_const_mul]
  apply p.mean_mono
  intro x
  rw [sq, ← sub_mul]
  apply (le_abs_self _).trans
  rw [abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (hc x) (abs_nonneg _)

variable {U V : Type*} [Fintype U] [Fintype V]
  (ν : CriticalState) (P : Instrument U) (Q : Instrument V) {S T : Finset Site}

/-- The observed pair table, for any implementation supported on the two records. -/
theorem observed_eq_prediction (hp : P.sites ⊆ S) (hq : Q.sites ⊆ T) :
    observedDensity ν P Q =
      ((microscopic ν S).pair (microscopic ν T)).prediction
        (separate (P.given ν S) (Q.given ν T)) (Report.kernel ν S T) := by
  obtain ⟨p, hp'⟩ := P.exists_onPattern hp
  obtain ⟨q, hq'⟩ := Q.exists_onPattern hq
  have gp : P.given ν S = p := by
    funext x
    ext a
    rw [← given_onPattern ν p]
    simp only [Instrument.given, hp']
  have gq : Q.given ν T = q := by
    funext y
    ext b
    rw [← given_onPattern ν q]
    simp only [Instrument.given, hq']
  rw [gp, gq]
  refine Eq.trans ?_ (observed_onPattern ν p q)
  funext z
  simp only [observedDensity, Instrument.law, together, hp', hq']

def microscopicEnergy (S T : Finset Site) : ℝ :=
  ((microscopic ν S).pair (microscopic ν T)).energy (Report.kernel ν S T)

/-- Mean-square discrepancy on the independent product space with the
actual sampling of both reports. -/
def squaredError (S T : Finset Site) : ℝ :=
  ((microscopic ν S).pair (microscopic ν T)).mean fun z =>
    (separate (P.given ν S) (Q.given ν T) z).mean fun y =>
      (Report.kernel ν S T z - observedDensity ν P Q y) ^ 2

lemma squaredError_nonneg (S T : Finset Site) :
    0 ≤ squaredError ν P Q S T :=
  Law.mean_nonneg _ fun _ => Law.mean_nonneg _ fun _ => sq_nonneg _

theorem squaredError_eq (hp : P.sites ⊆ S) (hq : Q.sites ⊆ T) :
    squaredError ν P Q S T = microscopicEnergy ν S T - observedEnergy ν P Q := by
  have ha := square_identity ((microscopic ν S).pair (microscopic ν T))
    (separate (P.given ν S) (Q.given ν T)) (Report.kernel ν S T)
  rw [← observed_eq_prediction ν P Q hp hq] at ha
  have he : ((microscopic ν S).pair (microscopic ν T)).bind
      (separate (P.given ν S) (Q.given ν T)) = (P.law ν.val).pair (Q.law ν.val) := by
    exact (Law.pair_bind _ _ _ _).trans (congrArg₂ Law.pair
      (P.bind_given ν S) (Q.bind_given ν T))
  rw [he] at ha
  exact ha

theorem squaredError_le (hp : P.sites ⊆ S) (hq : Q.sites ⊆ T)
    {C : ℝ} (hc : ∀ z, |Report.kernel ν S T z| ≤ C) :
    squaredError ν P Q S T ≤ C * error ν P Q S T := by
  unfold squaredError error
  rw [observed_eq_prediction ν P Q hp hq, square_identity]
  exact energy_le_L1 _ _ _ hc

end UniqueCFT.Report.Collar
end
