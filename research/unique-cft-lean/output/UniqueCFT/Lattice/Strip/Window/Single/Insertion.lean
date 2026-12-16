module

public import UniqueCFT.Lattice.Strip.Window.Single.Coupling
public import UniqueCFT.Entropy.Transfer.Insertion
public import UniqueCFT.Entropy.MatrixUniform

/-! The scalar inserted by a recovered matrix is its action on the
square-root vacuum of the full finite observation. This is the same
normalization as the finite conditional-law insertion. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow

open Entropy Filter MeasureTheory
open scoped Topology
open Kosaki QFTModel.Ising3D
open scoped Matrix Matrix.Norms.L2Operator

namespace Single

section

variable {S V : Finset PlaneSite} (ν : CriticalState) (hs : S ⊆ V)

theorem vacuum_pair (s : Pattern S) (t : Pattern (V \ S)) :
    vacuum ν hs s t = Real.sqrt (Transfer.pair (planeLaw ν) S (V \ S) s t) := by
  simp only [vacuum, Fiber.vector, PiLp.toLp_apply, Entropy.weight, Mutual.subsetSplit,
    cylinder_split_symm, Transfer.pair]

theorem vacuum_sq (s : Pattern S) (t : Pattern (V \ S)) :
    vacuum ν hs s t ^ 2 = Transfer.pair (planeLaw ν) S (V \ S) s t := by
  rw [vacuum_pair, Real.sq_sqrt (Transfer.pair_nonneg _ _ _)]

theorem act_vacuum_pair (X : Matrix (Pattern S) (Pattern S) ℝ)
    (s : Pattern S) (t : Pattern (V \ S)) :
    act ν hs X (fun _ => 1) ((Mutual.subsetSplit hs).symm (s, t)) =
      Transfer.vacuumAction X (fun i => Transfer.pair (planeLaw ν) S (V \ S) i t) s := by
  simp only [act_vacuum, vacuum_pair, Transfer.vacuumAction]

theorem act_vacuum_read (X : Matrix (Pattern S) (Pattern S) ℝ) (x : PlaneSite → Bool) :
    act ν hs X (fun _ => 1) (readPattern V x) =
      Transfer.vacuumAction X
        (fun i => Transfer.pair (planeLaw ν) S (V \ S) i (readPattern (V \ S) x)) (readPattern S x) := by
  have he : (Mutual.subsetSplit hs).symm (readPattern S x, readPattern (V \ S) x) =
      readPattern V x := (Mutual.subsetSplit hs).symm_apply_apply (readPattern V x)
  exact (congrArg (act ν hs X (fun _ => 1)) he.symm).trans (act_vacuum_pair ν hs X _ _)

end

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    (r : UniqueCFT.Transfer.Realization ν p a μ)
    {S V : ℕ → Finset PlaneSite} (hs : ∀ n, S n ⊆ V n) (hV : Germ.Exhausts a V)
    {X : ∀ n, Matrix (Pattern (S n)) (Pattern (S n)) ℝ}
    {x : Plane μ →L[ℝ] Plane μ}

abbrev Approximates (X : ∀ n, Matrix (Pattern (S n)) (Pattern (S n)) ℝ)
    (x : Plane μ →L[ℝ] Plane μ) :=
  MatrixApproximation (fun n => representation (Pattern (S n)) (Pattern (V n \ S n)))
    (coupling r hs hV).compare X x

theorem vacuum_limit (h : Approximates r hs hV X x) :
    Tendsto (fun n => observe r n (V n) (act ν (hs n) (X n) (fun _ => 1))) atTop
      (𝓝 (embed μ (x (one μ)))) := by
  have ht := (coupling r hs hV).strong_iff.mp (h.strong.act _ _ (strong_vacuum r hs hV))
  refine ht.congr fun n => ?_
  have hv : (chart ν (hs n)).read (vacuum ν (hs n)) = fun _ _ => 1 := by
    funext i j
    exact div_self ((chart ν (hs n)).nonzero _ _)
  have he := read_action (ν := ν) (hs n) (X n) (vacuum ν (hs n))
  rw [hv] at he
  exact congrArg (draw ν (Likelihood.sample_law r n) (V n)).lift he

theorem observe_vacuum (X : ∀ n, Matrix (Pattern (S n)) (Pattern (S n)) ℝ) (n : ℕ) :
    observe r n (V n) (act ν (hs n) (X n) (fun _ => 1)) =ᵐ[Coupling.law μ]
      fun ω => Transfer.vacuumAction (X n) (fun i => Transfer.pair (planeLaw ν) (S n)
        (V n \ S n) i (readPattern (V n \ S n) (Likelihood.sample r n ω)))
          (readPattern (S n) (Likelihood.sample r n ω)) :=
  (observe_ae r n _ _).trans (.of_forall fun _ => act_vacuum_read ν (hs n) (X n) _)

end Single

end UniqueCFT.StripWindow
end
