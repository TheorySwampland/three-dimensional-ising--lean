module

public import UniqueCFT.Observation.SignalDyadic
public import UniqueCFT.Lattice.Observation.Grid
public import UniqueCFT.Lattice.Mixing.Shell
public import UniqueCFT.Lattice.ExternalField.PinnedAverage
public import UniqueCFT.Lattice.Wiring.Arm
public import IsingI.Wired.Local
import Mathlib.Tactic.Ring

/-! Local predictors for the finite critical free Ising prior. The shell
projection computes the conditional spin mean in every exterior test.
A signed pinning limit bounds the predictor by the wired arm. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Gibbs

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid
open IsingI Harnack Mixing Signal Filter
open scoped Classical

variable {D : Finset Site} {I : Type*} (a : I → ↥D)

/-- Conditional mean of the spin given its lattice shell. -/
def shellPredictor (s : ℕ) (i : I) : (↥D → Bool) → ℝ :=
  project (coupling (graph D)) (surface D (a i).val s) (spin a i)

/-- A block reads all spins outside the union of its open neighborhoods.
Ignoring the missing entries is implemented by setting them to false. -/
def blockRecord (T : Finset I) (s : ℕ) (ω : ↥D → Bool) (y : ↥D) : Bool :=
  if ∀ i ∈ T, s ≤ latticeRadius (y.val - (a i).val) then ω y else false

theorem shellPredictor_local (s : ℕ) (i : I) :
    SpinLocal (surface D (a i).val s) (shellPredictor a s i) :=
  project_local _ _ _

theorem shellPredictor_zero : shellPredictor a 0 = spin a := by
  funext i ω
  let J := coupling (graph D)
  let U := surface D (a i).val 0
  let η := fun x : ↥U => ω x.val
  change Contact.observed J U η (spin a i) / Contact.observed J U η (fun _ => 1) = _
  rw [div_eq_iff (Contact.observed_pos J U η).ne']
  unfold Contact.observed
  rw [Finset.mul_sum]
  have hi : a i ∈ U := by simp [U, latticeRadius]
  refine Finset.sum_congr rfl fun τ _ => ?_
  split
  · next h =>
    have he : τ (a i) = ω (a i) := congrFun h ⟨a i, hi⟩
    rw [spin, spin, he, mul_one, mul_comm]
  · rw [mul_zero]

theorem shellPredictor_eq_pinned (s : ℕ) (i : I) (ω : ↥D → Bool) :
    shellPredictor a s i ω =
      pinnedAverage (coupling (graph D)) 0 (surface D (a i).val s)
        (fun x => ω x.val) (spin a i) := by
  simp only [shellPredictor, project, Contact.observed, pinnedAverage, pinnedMass,
    pinnedPart, patternEvent, Set.mem_ofPred_eq, mul_one]
  congr 1 <;> refine Finset.sum_congr rfl fun τ _ => ?_ <;> split <;> simp_all

theorem abs_shellPredictor_le_arm {s : ℕ} (hs : 0 < s) (i : I) (ω : ↥D → Bool) :
    |shellPredictor a s i ω| ≤ wiredArm s := by
  rw [shellPredictor_eq_pinned]
  apply le_of_tendsto (tendsto_pinnedAverage _ _ _ _ _).abs
  refine Eventually.of_forall fun t => abs_mean_le_wiredArm D (a i) s hs _ ?_
  intro y hy
  have h : y ∉ surface D (a i).val s := mt mem_surface.mp hy.ne
  simp [patternField, h]

private theorem sum_prior_mul_aux {V : Type*} [Fintype V] [DecidableEq V]
    (J : V → V → ℝ) (G F : (V → Bool) → ℝ) :
    ∑ ω, prior J 0 ω * G ω * F ω = DSS.average J 0 (fun ω => F ω * G ω) := by
  rw [DSS.average, Finset.sum_div]
  refine Finset.sum_congr ?_ fun ω _ => ?_
  · congr! 1
  · rw [prior]; ring

theorem shellPredictor_predicts (T : Finset I) {i : I} (hi : i ∈ T)
    {s t : ℕ} (h : s ≤ t) :
    Predicts (gridPrior D) (spin a i) (shellPredictor a s i) (blockRecord a T t) := by
  intro G hG
  have hspin : SpinLocal (inside D (a i).val s) (spin a i) := by
    intro ω τ he
    exact congrArg DSS.sgn (he (a i) (by simp [latticeRadius]))
  have hout : SpinLocal (outside D (a i).val s) G := by
    intro ω τ he
    apply hG
    funext y
    unfold blockRecord
    split
    · next hy => exact he y (mem_outside.mpr (h.trans (hy i hi)))
    · rfl
  unfold gridPrior
  rw [sum_prior_mul_aux, sum_prior_mul_aux]
  exact (average_project_inside D (a i).val s (spin a i) G hspin hout).symm

/-- A remote shell prediction is determined by a given block record. -/
theorem shellPredictor_eq_of_separated (T : Finset I) {i : I} {s t : ℕ}
    (hsep : ∀ j ∈ T, s + t ≤ latticeRadius ((a j).val - (a i).val))
    {ω τ : ↥D → Bool} (he : blockRecord a T t ω = blockRecord a T t τ) :
    shellPredictor a s i ω = shellPredictor a s i τ := by
  apply shellPredictor_local
  intro y hy
  have h : ∀ j ∈ T, t ≤ latticeRadius (y.val - (a j).val) := by
    intro j hj
    have hr := (hsep j hj).trans (radius_triangle (a j).val y.val (a i).val)
    rw [radius_symm (a j).val y.val, mem_surface.mp hy] at hr
    omega
  simpa only [blockRecord, ite_eq_left h] using congrFun he y

end UniqueCFT.Observation.Gibbs
end
