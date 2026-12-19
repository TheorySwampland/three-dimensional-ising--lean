module

public import StressTensor.IsingIII.Conservation.Contact.Definition
public import QFTModel.Ising3D.Definition
public import NonzeroQFT.FreeState

/-! # Contact cancellation in a free cube

An extra pattern on the contact block can be exchanged with the pattern
present in a sampled configuration. The resulting involution converts
the Gibbs sum into a sum of conditional numerators with fixed exteriors.
-/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Conservation.Lattice

open QFTModel.Ising3D
open ConstructiveQFT.Model.Ising3D.ScalingLimit (extendBoxConfig)

variable {m r : ℕ} {β : ℝ} {F : Reading}

private theorem inner_le (h : m ≤ r) : cube m ⊆ box r := by
  intro p hp
  apply Fintype.mem_piFinset.mpr
  intro i
  have hpi := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hp i)
  exact Finset.mem_Icc.mpr (by constructor <;> omega)

private theorem next_le {p : Loc} (hp : p ∈ cube m) (i : Fin 3) :
    p + axis i ∈ cube (m + 1) := by
  apply Fintype.mem_piFinset.mpr
  intro j
  have hpj := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hp j)
  rw [Finset.mem_Icc, Pi.add_apply, axis, Pi.single_apply]
  split <;> constructor <;> omega

private theorem prev_le {p : Loc} {i : Fin 3} (hp : p + axis i ∈ cube m) :
    p ∈ cube (m + 1) := by
  apply Fintype.mem_piFinset.mpr
  intro j
  have hpj := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hp j)
  rw [Pi.add_apply, axis, Pi.single_apply] at hpj
  rw [Finset.mem_Icc]
  split at hpj <;> constructor <;> omega

private def replaceBlock (σ : BoxConfig r) (η : ↥(cube m) → Bool) : BoxConfig r :=
  fun p => if h : p.val ∈ cube m then η ⟨p.val, h⟩ else σ p

private theorem replace_extend (h : m ≤ r) (σ : BoxConfig r) (η : ↥(cube m) → Bool) :
    extendBoxConfig (replaceBlock σ η) = fill m (extendBoxConfig σ) η := by
  funext p
  change (if hp : p ∈ box r then replaceBlock σ η ⟨p, hp⟩ else false) =
    if hp : p ∈ cube m then η ⟨p, hp⟩ else
      (if hp : p ∈ box r then σ ⟨p, hp⟩ else false)
  by_cases hp : p ∈ cube m
  · simp [hp, inner_le h hp, replaceBlock]
  · by_cases hr : p ∈ box r <;> simp [hp, hr, replaceBlock]

private def swapBlock (h : m ≤ r) (p : BoxConfig r × (↥(cube m) → Bool)) :
    BoxConfig r × (↥(cube m) → Bool) :=
  (replaceBlock p.1 p.2, fun x => p.1 ⟨x.val, inner_le h x.property⟩)

private theorem swap_involutive (h : m ≤ r) : Function.Involutive (swapBlock h) := by
  rintro ⟨σ, η⟩
  apply Prod.ext
  · funext p
    by_cases hp : p.val ∈ cube m <;> simp [swapBlock, replaceBlock, hp]
  · funext p
    simp [swapBlock, replaceBlock]

private def bonds (σ : BoxConfig r) (p : Loc) : ℝ :=
  localSpin .free σ p * ∑ i : Fin 3, localSpin .free σ (p + axis i)

private theorem weight_eq (β : ℝ) (σ : BoxConfig r) :
    weight β .free σ = Real.exp (β * ∑ p ∈ box r, bonds σ p) := by
  have hz (y : Loc) :
      (if y ∈ box r then 0 else localSpin .free σ y) = 0 := by
    by_cases hy : y ∈ box r <;> simp [hy, localSpin]
  rw [← Finset.sum_coe_sort]
  simp only [weight, hz, add_zero, bonds, axis]

private theorem exterior_spin (σ : BoxConfig r) (η : ↥(cube m) → Bool)
    {p : Loc} (hp : p ∉ cube m) :
    localSpin .free (replaceBlock σ η) p = localSpin .free σ p := by
  simp [localSpin, replaceBlock, hp]

private theorem exterior_bonds (σ : BoxConfig r) (η : ↥(cube m) → Bool)
    {p : Loc} (hp : p ∉ cube (m + 1)) :
    bonds (replaceBlock σ η) p = bonds σ p := by
  have ha : p ∉ cube m := fun h => hp (inner_le (Nat.le_succ m) h)
  rw [bonds, bonds, exterior_spin σ η ha]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => exterior_spin σ η (fun h => hp (prev_le h))

private theorem interior_spin (σ : BoxConfig r) {p : Loc} (hp : p ∈ box r) :
    localSpin .free σ p = value (extendBoxConfig σ) p := by
  change (if h : p ∈ box r then (if σ ⟨p, h⟩ then 1 else -1) else (0 : ℝ)) =
    if (if h : p ∈ box r then σ ⟨p, h⟩ else false) then 1 else -1
  simp [hp]

private theorem weight_factor (β : ℝ) (h : m + 2 ≤ r) (σ : BoxConfig r)
    (η : ↥(cube m) → Bool) :
    weight β .free (replaceBlock σ η) =
      blockWeight β m (fill m (extendBoxConfig σ) η) *
        Real.exp (β * ∑ p ∈ box r \ cube (m + 1), bonds σ p) := by
  have he : (∑ p ∈ box r \ cube (m + 1), bonds (replaceBlock σ η) p) =
      ∑ p ∈ box r \ cube (m + 1), bonds σ p :=
    Finset.sum_congr rfl fun _ hp => exterior_bonds σ η (Finset.mem_sdiff.mp hp).2
  rw [← replace_extend (by omega : m ≤ r), weight_eq, blockWeight, ← Real.exp_add,
    ← mul_add, ← Finset.sum_sdiff (inner_le (by omega : m + 1 ≤ r)), he, add_comm]
  congr 3
  apply Finset.sum_congr rfl
  intro p hp
  rw [bonds, interior_spin _ (inner_le (by omega : m + 1 ≤ r) hp)]
  congr 1
  exact Finset.sum_congr rfl fun i _ => interior_spin _ (inner_le h (next_le hp i))

/-- The unnormalized free-box average already vanishes before taking a
limit. The contact block may have arbitrary exterior-dependent factors. -/
theorem free_sum_contact (hc : Contact β m F) (h : m + 2 ≤ r) :
    ∑ σ : BoxConfig r, F (extendBoxConfig σ) * weight β .free σ = 0 := by
  let W (σ : BoxConfig r) := F (extendBoxConfig σ) * weight β .free σ
  have hs (σ : BoxConfig r) : ∑ η : ↥(cube m) → Bool, W (replaceBlock σ η) = 0 := by
    simp only [W, weight_factor β h, replace_extend (by omega : m ≤ r), ← mul_assoc,
      ← Finset.sum_mul, hc (extendBoxConfig σ), zero_mul]
  let e := Function.Involutive.toPerm _ (swap_involutive (by omega : m ≤ r))
  have hsum := Equiv.sum_comp e (fun p => W p.1)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at hsum
  change (∑ σ : BoxConfig r, ∑ η : ↥(cube m) → Bool, W (replaceBlock σ η)) =
    ∑ σ : BoxConfig r, ∑ _η : ↥(cube m) → Bool, W σ at hsum
  simp only [hs, Finset.sum_const_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.mul_sum] at hsum
  have hn : (Fintype.card (↥(cube m) → Bool) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos (α := ↥(cube m) → Bool)).ne'
  exact (mul_eq_zero.mp hsum.symm).resolve_left hn

end StressTensor.IsingIII.Conservation.Lattice
