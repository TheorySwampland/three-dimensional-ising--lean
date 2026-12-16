module

public import UniqueCFT.Conformal.Radial.Mode
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

/-! Reindexing the finite energy expansion by exponential bases
on a geometric sequence of grid lengths. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Radial.LowModes

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Filter
open scoped Topology

variable {μ : FieldLaw} {Δ : ℝ} {hs : IsScaleCovariant μ Δ} (M : LowModes hs)
    {b : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

def rate (b : ℕ) (d : ℝ) := (b:ℝ)^(3-d)

theorem rate_injective (hb : 1 < b) : Function.Injective (rate b) := by
  intro d e h
  have h' : 3-d = 3-e :=
    (Real.strictMono_rpow_of_base_gt_one (Nat.one_lt_cast.mpr hb)).injective h
  linarith only [h']

def bases (b : ℕ) : Finset ℝ := M.levels.image (rate b)

theorem bases_one (hb : 1 < b) : ∀ z ∈ M.bases b, 1 ≤ z := by
  intro z hz
  obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hz
  exact Real.one_le_rpow (Nat.one_lt_cast.mpr hb).le (sub_nonneg.mpr (M.range d hd).2)

theorem rate_pow (b n : ℕ) (d : ℝ) :
    (rate b d)^n = ((b^n:ℕ):ℝ)^(3-d) := by
  rw [rate,Nat.cast_pow,← Real.rpow_natCast_mul (Nat.cast_nonneg _),
    mul_comm (n:ℝ),Real.rpow_mul_natCast (Nat.cast_nonneg _)]

theorem reindex (hb : 1 < b) {g : ℕ → F} {v : ℝ → F}
    (h : Tendsto (fun N : ℕ => g N - ∑ d ∈ M.levels, (N:ℝ)^(3-d) • v d)
      atTop (𝓝 0)) :
    ∃ c : ℝ → F, Tendsto (fun n : ℕ => g (b^n) - ∑ z ∈ M.bases b, (z^n) • c z)
      atTop (𝓝 0) := by
  let c := v ∘ Function.invFun (rate b)
  refine ⟨c,(h.comp (tendsto_pow_atTop_atTop_of_one_lt hb)).congr' ?_⟩
  refine Eventually.of_forall fun n => ?_
  simp only [Function.comp_apply,bases,Finset.sum_image (rate_injective hb).injOn]
  simp only [c,Function.comp_apply,Function.leftInverse_invFun (rate_injective hb) _,rate_pow]

end UniqueCFT.Radial.LowModes
end
