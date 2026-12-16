module

public import UniqueCFT.Analysis.Modular.Tail
public import UniqueCFT.Analysis.Modular.Vacuum
public import UniqueCFT.Conformal.Domain.Edge

/-! The spectral requirements of the graph estimate follow from the
standard real subspace. The stability of a chosen class of operators
under the modular action is separate from the spectral construction. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular

open Diamond Diamond.Domain
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (S : StandardSubspace E)

/-- The real restriction of the modular unitary group. -/
def evolution (t : ℝ) : E →L[ℝ] E := (motion S t).toContinuousLinearMap.restrictScalars ℝ

/-- The skew generator on differentiable vectors. -/
def skew (x : E) := deriv (fun t => motion S t x) 0

theorem skew_low (n : ℕ) (x : E) :
    HasDerivAt (fun t => motion S t (low S n x)) (Complex.I • generator S n (low S n x)) 0 := by
  simp_rw [motion_low]
  exact approx_derivative _ _ _

theorem low_bound (n : ℕ) (x : E) : ‖low S n x‖ ≤ ‖x‖ := by
  have hb : ‖low S n‖ ≤ 1 := by
    apply norm_cfc_le zero_le_one
    intro s _
    rw [Real.norm_of_nonneg (middle_mem n s).1]
    exact (middle_mem n s).2
  exact ((low S n).le_of_opNorm_le hb x).trans_eq (one_mul _)

theorem skew_low_bound (n : ℕ) (x : E) :
    ‖skew S (low S n x)‖ ≤ (16 : ℝ)^n * ‖x‖ := by
  rw [skew, (skew_low S n x).deriv, norm_smul, Complex.norm_I, one_mul]
  exact ((generator S n).le_of_opNorm_le (generator_bound S n) _).trans
    (mul_le_mul_of_nonneg_left (low_bound S n x) (level_pos n).le)

/-- Algebraic stability, stated on a chosen class of bounded operators. -/
def Stable (D : Set (E →L[ℝ] E)) : Prop :=
  ∀ Y ∈ D, ∀ t, (evolution S (-t)).comp (Y.comp (evolution S t)) ∈ D

variable {S} {Ω : E} {D : Set (E →L[ℝ] E)}

/-- A modular action for a vacuum common to the two real subspaces and a
stable family of bounded operators. -/
def action (hΩ : Ω ∈ S.toClosedSubmodule) (hΩ' : Ω ∈ S.toClosedSubmodule.symplComp)
    (hD : Stable S D) : ModularAction E where
  Ω := Ω
  V := evolution S
  J := skew S
  commutant := D
  at_zero := motion_zero S
  vacuum := fun t => motion_vacuum hΩ hΩ' t
  isometry := fun t x y => (motion S t).inner_map_map x y
  continuous := motion_joint S
  stable := hD

/-- The low cutoff and its derivative bound are internal to the group. -/
def resolution (hΩ : Ω ∈ S.toClosedSubmodule) (hΩ' : Ω ∈ S.toClosedSubmodule.symplComp)
    (hD : Stable S D) : Resolution (action hΩ hΩ' hD) where
  group := motion_add S
  generator := fun _ _ h => h.deriv
  low n := (low S n).restrictScalars ℝ
  nested := low_nested S
  contract := high_bound S
  smooth n x := by
    change HasDerivAt (fun t => motion S t (low S n x)) (skew S (low S n x)) 0
    rw [skew, (skew_low S n x).deriv]
    exact skew_low S n x
  bound := skew_low_bound S

/-- Split the complementary cutoff into two complex-linear tails. -/
def split (hΩ : Ω ∈ S.toClosedSubmodule) (hΩ' : Ω ∈ S.toClosedSubmodule.symplComp)
    (hD : Stable S D) : Split (resolution hΩ hΩ' hD) where
  plus := plus S
  minus := minus S
  high_eq := high_eq S
  plus_bound := plus_bound S
  minus_bound := minus_bound S

/-- Negative tail on the original Tomita graph. -/
theorem minus_edge (S : StandardSubspace E) :
    EdgeBound (minus S) {p : E × E | Graph S p.1 p.2} :=
  ⟨fun _ hp n => Graph.minus_bound hp n⟩

/-- Positive tail on the complementary Tomita graph. -/
theorem plus_edge (S : StandardSubspace E) :
    EdgeBound (plus S) {p : E × E | Graph S.symplComp p.1 p.2} :=
  ⟨fun _ hp n => Graph.plus_bound hp n⟩

end UniqueCFT.Modular
end
