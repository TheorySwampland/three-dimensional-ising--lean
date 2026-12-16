module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! Subset convolution and triangular division for finite-domain partition functions. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent.Graph

variable {V : Type} [DecidableEq V]

/-- Sum over ordered decompositions into two disjoint domains. -/
def conv (F G : Finset V → ℝ) (D : Finset V) : ℝ :=
  ∑ S ∈ D.powerset, F S * G (D \ S)

/-- Point mass at the empty domain. -/
def convUnit (D : Finset V) : ℝ := if D = ∅ then 1 else 0

theorem conv_unit_left (F : Finset V → ℝ) : conv convUnit F = F := by
  funext D
  rw [conv, Finset.sum_eq_single_of_mem ∅ (Finset.empty_mem_powerset D)]
  · simp [convUnit]
  · intro S _ hS
    simp [convUnit, hS]

theorem conv_comm (F G : Finset V → ℝ) : conv F G = conv G F := by
  funext D
  have hm : ∀ S ∈ D.powerset, D \ S ∈ D.powerset :=
    fun _ _ => Finset.mem_powerset.mpr Finset.sdiff_subset
  have hi : ∀ S ∈ D.powerset, D \ (D \ S) = S :=
    fun _ hS => Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hS)
  refine Finset.sum_nbij' (D \ ·) (D \ ·) hm hm hi hi ?_
  intro S hS
  rw [hi S hS, mul_comm]

theorem conv_unit_right (F : Finset V → ℝ) : conv F convUnit = F := by
  rw [conv_comm, conv_unit_left]

theorem conv_assoc (F G H : Finset V → ℝ) : conv (conv F G) H = conv F (conv G H) := by
  rw [conv_comm (conv F G) H, conv_comm G H]
  funext D
  simp only [conv, Finset.mul_sum]
  have he : ∀ S T : Finset V,
      S ∈ D.powerset ∧ T ∈ (D \ S).powerset ↔ S ∈ (D \ T).powerset ∧ T ∈ D.powerset := by
    intro S T
    simp only [Finset.mem_powerset, Finset.subset_sdiff]
    exact ⟨fun h => ⟨⟨h.1, h.2.2.symm⟩, h.2.1⟩, fun h => ⟨h.1.1, h.2, h.1.2.symm⟩⟩
  rw [Finset.sum_comm' he]
  refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun T _ => ?_
  rw [sdiff_sdiff_comm, mul_left_comm]

theorem conv_add_left (F G H : Finset V → ℝ) : conv (F + G) H = conv F H + conv G H := by
  funext D
  simp only [conv, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem conv_smul_left (t : ℝ) (F G : Finset V → ℝ) : conv (t • F) G = t • conv F G := by
  funext D
  simp only [conv, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

theorem conv_nonneg {F G : Finset V → ℝ} (hf : 0 ≤ F) (hg : 0 ≤ G) : 0 ≤ conv F G := by
  intro D
  exact Finset.sum_nonneg fun S _ => mul_nonneg (hf S) (hg (D \ S))

theorem conv_mono_left {F G H : Finset V → ℝ} (hfg : F ≤ G) (hh : 0 ≤ H) :
    conv F H ≤ conv G H := by
  intro D
  exact Finset.sum_le_sum fun S _ => mul_le_mul_of_nonneg_right (hfg S) (hh (D \ S))

/-- The diagonal term is the only one which uses the full domain in the first argument. -/
theorem conv_eq_add_ssubsets (F G : Finset V → ℝ) (D : Finset V) :
    conv F G D = F D * G ∅ + ∑ S ∈ D.ssubsets, F S * G (D \ S) := by
  rw [conv, ← Finset.add_sum_erase _ _ (Finset.mem_powerset_self D), Finset.sdiff_self]
  rfl

/-- Division is triangular on strict subdomains, even for an infinite vertex set. -/
theorem conv_solve (F G : Finset V → ℝ) (hg : G ∅ = 1) : ∃ W, conv W G = F := by
  let W : Finset V → ℝ := fun D => Finset.strongInductionOn (p := fun _ => ℝ) D fun T rec =>
    F T - ∑ S ∈ T.ssubsets.attach, rec S.val (Finset.mem_ssubsets.mp S.property) * G (T \ S.val)
  refine ⟨W, ?_⟩
  funext D
  have hW : W D = F D - ∑ S ∈ D.ssubsets, W S * G (D \ S) := by
    rw [← Finset.sum_attach]
    unfold W
    rw [Finset.strongInductionOn_eq D]
  rw [conv_eq_add_ssubsets, hg, mul_one, hW, sub_add_cancel]

theorem conv_cancel_right {F G H : Finset V → ℝ} (hh : H ∅ = 1) (h : conv F H = conv G H) :
    F = G := by
  obtain ⟨W, hw⟩ := conv_solve convUnit H hh
  have h' := congrArg (fun U => conv U W) h
  rw [conv_assoc, conv_assoc, conv_comm H W, hw, conv_unit_right, conv_unit_right] at h'
  exact h'

end ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent.Graph
end
