module

public import StressTensor.IsingIII.RealTime.Form
public import StressTensor.IsingIII.RealTime.Schur.Weight

/-! Unit energy bands of the same positive-gap form. Both inverse heat
factors are compact frequency multipliers. The exact compression formula
is valid for every pair of positive gaps, independently of the gaps
chosen to estimate the operator norm. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT UniqueCFT.GNS.Spectrum
open UniqueCFT.Diamond.Domain.Magnetic.Plane (Place join join_zero join_succ foot foot_join join_foot join_shift)
open scoped InnerProductSpace ComplexConjugate

attribute [local instance] Wick.plane_le

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {a : ℕ → ℝ}
    {h : IsMagneticCFTLimit ν z μ R Δ} {p : NormalizationTest} {ha : IsVanishingMesh a}

def width (m n : ℕ) : ℝ := (1 + (m : ℝ) + n)⁻¹

theorem width_pos (m n : ℕ) : 0 < width m n := by unfold width; positivity

theorem width_left (m n : ℕ) : ((m : ℝ)+1) * width m n ≤ 1 :=
  mul_inv_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)

theorem width_right (m n : ℕ) : ((n : ℝ)+1) * width m n ≤ 1 :=
  mul_inv_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) m]) (by positivity)

abbrev project (R : WightmanFamily 2) := Band.proj (evolution R)
abbrev undo (R : WightmanFamily 2) := Band.lift (evolution R)

theorem heat_undo (m : ℕ) {s : ℝ} (hs : 0 ≤ s) (ξ : GNS.space R) :
    (timeHeat R).T s (undo R m s ξ) = project R m ξ :=
  Band.heat_lift (spectrum R) m hs ξ

theorem project_heat (m : ℕ) {s : ℝ} (hs : 0 ≤ s) (ξ : GNS.space R) :
    project R m ((timeHeat R).T s ξ) = (timeHeat R).T s (project R m ξ) :=
  Band.proj_heat (spectrum R) m hs ξ

namespace Source

variable (D : Source h p ha) (M : Unit.Model μ R p) (y : Place)
    (i j : Fin 3) (m n : ℕ) {s t : ℝ}

/-- The point matrix between bands. No undamped point operator on all
of Hilbert space is needed to define these compressions. -/
def block : GNS.space R →L[ℂ] GNS.space R :=
  let r := width m n
  let hr := width_pos m n
  (undo R m r).adjoint.comp ((D.gap M y i j hr hr).comp (undo R n r))

theorem block_inner (ξ η : GNS.space R) :
    ⟪ξ, D.block M y i j m n η⟫_ℂ =
      ⟪undo R m (width m n) ξ,
        D.gap M y i j (width_pos m n) (width_pos m n) (undo R n (width m n) η)⟫_ℂ :=
  ContinuousLinearMap.adjoint_inner_right _ _ _

theorem block_at (hs : 0 < s) (ht : 0 < t) (ξ η : GNS.space R) :
    ⟪ξ, D.block M y i j m n η⟫_ℂ =
      ⟪undo R m s ξ, D.gap M y i j hs ht (undo R n t η)⟫_ℂ := by
  rw [D.block_inner]
  exact D.gap_compatible M y i j _ _ hs ht (by rw [heat_undo m (width_pos m n).le,
    heat_undo m hs.le]) (by rw [heat_undo n (width_pos m n).le, heat_undo n ht.le])

theorem block_heat (hs : 0 < s) (ht : 0 < t) (ξ η : GNS.space R) :
    ⟪(timeHeat R).T s ξ, D.block M y i j m n ((timeHeat R).T t η)⟫_ℂ =
      ⟪project R m ξ, D.gap M y i j hs ht (project R n η)⟫_ℂ := by
  rw [D.block_inner]
  exact D.gap_compatible M y i j _ _ hs ht (by rw [heat_undo m (width_pos m n).le,
    project_heat m hs.le]) (by rw [heat_undo n (width_pos m n).le, project_heat n ht.le])

theorem block_input (η : GNS.space R) :
    D.block M y i j m n (project R n η) = D.block M y i j m n η := by
  simp only [block, ContinuousLinearMap.comp_apply, undo, project, Band.lift_proj]

theorem block_output (η : GNS.space R) :
    project R m (D.block M y i j m n η) = D.block M y i j m n η := by
  apply ext_inner_left ℂ
  intro ξ
  rw [project, ← Band.proj_inner, D.block_inner, D.block_inner]
  simp only [undo, Band.lift_proj]

theorem block_mem (η : GNS.space R) :
    D.block M y i j m n η ∈ Band.space (evolution R) m :=
  (D.block_output M y i j m n η) ▸ Band.proj_mem (evolution R) m (D.block M y i j m n η)

theorem block_hermitian (ξ η : GNS.space R) :
    ⟪ξ, D.block M y i j m n η⟫_ℂ = ⟪D.block M y i j n m ξ, η⟫_ℂ := by
  rw [← inner_conj_symm _ η, D.block_inner, D.block_at M y i j n m (width_pos m n)
    (width_pos m n), D.gap_hermitian]

def blockCost : ℝ := D.cost * Real.exp 1 * Real.exp 1

theorem blockCost_pos : 0 < D.blockCost :=
  mul_pos (mul_pos D.cost_pos (Real.exp_pos _)) (Real.exp_pos _)

/-- The two exponentials cost at most e each. This also retains both
projected norms for direct use in convergent double series. -/
theorem block_estimate (ξ η : GNS.space R) :
    ‖⟪ξ, D.block M y i j m n η⟫_ℂ‖ ≤ D.blockCost * Schur.growth m n *
      ‖project R m ξ‖ * ‖project R n η‖ := by
  have hp := width_pos m n
  have hb := D.gap_bound M y i j hp hp
  have hw : ((width m n)^3)⁻¹ = Schur.growth m n := by
    unfold width Schur.growth
    rw [inv_pow, inv_inv]
  rw [min_self, hw] at hb
  have hg := Schur.growth_pos m n
  have hl := Band.norm_lift_proj (spectrum R) m hp.le (width_left m n) ξ
  have hr := Band.norm_lift_proj (spectrum R) n hp.le (width_right m n) η
  have hc := D.cost_pos
  rw [D.block_inner]
  refine (norm_inner_le_norm _ _).trans ?_
  refine (mul_le_mul hl ((D.gap M y i j hp hp).le_of_opNorm_le hb _ |>.trans
    (mul_le_mul_of_nonneg_left hr (by positivity))) (norm_nonneg _) (by positivity)).trans_eq ?_
  unfold blockCost Schur.growth project
  ring

theorem block_bound : ‖D.block M y i j m n‖ ≤ D.blockCost * Schur.growth m n := by
  have hc := mul_pos D.blockCost_pos (Schur.growth_pos m n)
  apply opNorm_of_matrix hc.le
  intro ξ η
  refine (D.block_estimate M y i j m n ξ η).trans ?_
  rw [← mul_assoc ‖ξ‖, mul_comm ‖ξ‖]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (Band.norm_proj _ _ _) hc.le)
    (Band.norm_proj _ _ _) (norm_nonneg _) (by positivity)

end Source
end StressTensor.IsingIII.RealTime
end
