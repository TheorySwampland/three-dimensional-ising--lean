module

public import UniqueCFT.Lattice.Report.Null.Coefficient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Rapid smallness at an inner radius, allowing a polynomial cost in
the outer one. The outer exponent is fixed before the requested rate. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Wide

open scoped Classical

variable {I A : Type} [CommRing A] [Algebra ℝ A]

def Decays (j m : I → ℕ) (f : I → ℝ) : Prop :=
  ∃ d : ℕ, ∀ p : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ s,
    (1+(m s:ℝ))^p * |f s| ≤ C * (1+(j s:ℝ))^d

def Small (j m : I → ℕ) (f : I → A) : Prop :=
  ∀ l : A →ₗ[ℝ] ℝ, Decays j m (fun s => l (f s))

variable {j m : I → ℕ}

namespace Decays

variable {f g : I → ℝ}

theorem add (hf : Decays j m f) (hg : Decays j m g) : Decays j m (fun s => f s+g s) := by
  obtain ⟨d,hd⟩ := hf
  obtain ⟨e,he⟩ := hg
  refine ⟨d+e,fun p => ?_⟩
  obtain ⟨C,hC,hc⟩ := hd p
  obtain ⟨D,hD,hh⟩ := he p
  refine ⟨C+D,add_nonneg hC hD,fun s => ?_⟩
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)).trans ?_
  rw [mul_add,add_mul]
  have hu : (1:ℝ) ≤ 1 + j s := le_add_of_nonneg_right (Nat.cast_nonneg _)
  exact add_le_add ((hc s).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hu (Nat.le_add_right _ _)) hC)) ((hh s).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hu (Nat.le_add_left _ _)) hD))

theorem neg (hf : Decays j m f) : Decays j m (fun s => -f s) := by
  simpa only [Decays,abs_neg] using hf

theorem sum {ι : Type} (t : Finset ι) {u : ι → I → ℝ} (hu : ∀ i, Decays j m (u i)) :
    Decays j m (fun s => ∑ i ∈ t, u i s) := by
  induction t using Finset.induction_on with
  | empty => exact ⟨0,fun _ => ⟨0,le_rfl,fun _ => by simp⟩⟩
  | @insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hu i).add ih

theorem mul (hf : Decays j m f) (hg : Decays j (fun _ => 0) g) :
    Decays j m (fun s => f s*g s) := by
  obtain ⟨d,hd⟩ := hf
  obtain ⟨e,he⟩ := hg
  obtain ⟨D,hD,hh⟩ := he 0
  simp only [pow_zero,one_mul] at hh
  refine ⟨d+e,fun p => ?_⟩
  obtain ⟨C,hC,hc⟩ := hd p
  refine ⟨C*D,mul_nonneg hC hD,fun s => ?_⟩
  rw [abs_mul,←mul_assoc,pow_add,mul_mul_mul_comm C D]
  exact mul_le_mul (hc s) (hh s) (abs_nonneg _) (by positivity)

end Decays

namespace Small
variable {f g : I → A}

theorem sub (hf : Small j m f) (hg : Small j m g) : Small j m (fun s => f s-g s) := by
  intro l
  simp only [sub_eq_add_neg,map_add,map_neg]
  exact (hf l).add (hg l).neg

theorem mul [FiniteDimensional ℝ A] (hf : Small j m f) (hg : Small j (fun _ => 0) g) :
    Small j m (fun s => f s*g s) := by
  intro l
  let b := Module.finBasis ℝ A
  let L := fun i => l.comp (LinearMap.mulLeft ℝ (b i))
  have he (s) : l (f s*g s) = ∑ i, b.coord i (f s) * L i (g s) := by
    conv_lhs => rw [← b.sum_repr (f s)]
    rw [Finset.sum_mul,map_sum]
    exact Finset.sum_congr rfl fun _ _ => by rw [smul_mul_assoc,map_smul]; rfl
  simp only [he]
  exact Decays.sum _ (u := fun i s => b.coord i (f s) * L i (g s)) fun i =>
    (hf (b.coord i)).mul (hg (L i))

end Small
end UniqueCFT.Report.Arc.Wide
end
