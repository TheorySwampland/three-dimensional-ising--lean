module

public import UniqueCFT.Lattice.Inner.Crown.Fee
public import UniqueCFT.Entropy.Curve.GateClip
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The cost of arbitrary separated pieces of a gate.  Dilating the
lattice changes the radii in the disk bound but leaves its price
unchanged.  The mesh depends only on the enclosing radius and the
minimum positive distance, and is independent of all prior records. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Curve.Gate

open Set Entropy.Partition Inner.Polygon.Rectangle QFTModel.Ising3D

def coord (N : ℝ) (ω : Circle × ℂ) (i : Site) := N⁻¹ • position ω i

private def mesh (g : Gate) : Geometry.Crown.Layout where
  X := 1000*g.δ
  d := 100*g.δ
  δ := g.δ
  s := 0
  c := 1
  R := g.R + 2000*g.δ
  positive := g.positive
  thin := le_rfl
  wide := by linarith
  room := by linarith only [g.radius]
  sine := le_rfl
  small := by norm_num
  cosine := by norm_num
  upper := le_rfl
  unit := by norm_num

variable {g : Gate} {N : ℝ} {A B : Set ℂ}

private theorem rescale {n : ℕ} {ω : Circle × ℂ} {e d : ℝ} (hN : 0 < N)
    (hd : Half.DiskBudget (planeBox n) (Pinned.profile (planeBoxLaw n) (planeBox n))
      (position ω) e (N*d)) :
    Half.DiskBudget (planeBox n) (Pinned.profile (planeBoxLaw n) (planeBox n))
      (coord N ω) e d := by
  intro z r hr U V hu hv h₁ h₂
  have hs (i : Site) : ‖position ω i - N • z‖ = N * ‖coord N ω i - z‖ := by
    calc
      _ = ‖N • (coord N ω i - z)‖ := by rw [smul_sub,coord,smul_inv_smul₀ hN.ne']
      _ = _ := by rw [norm_smul,Real.norm_of_nonneg hN.le]
  refine hd (N • z) (N*r) (mul_le_mul_of_nonneg_left hr hN.le) U V hu hv ?_ ?_
  · intro i hi
    rw [hs]
    exact mul_le_mul_of_nonneg_left (h₁ i hi) hN.le
  · intro i hi
    rw [hs,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (h₂ i hi) hN.le

private theorem apart.mesh_separated (h : g.apart A B) :
    g.mesh.Separated (A \ g.seam) (B \ g.seam) := by
  intro x hx
  obtain ⟨hr,hd⟩ := h x hx.1 hx.2
  refine ⟨?_,fun y hy => hd y hy.1 hy.2⟩
  change ‖x‖ ≤ 2*(g.R + 2000*g.δ)
  linarith only [g.positive,hr,g.radius]

theorem exists_fee (ν : CriticalState) :
    ∃ C : ℝ, 0 < C ∧ ∀ (g : Gate) {N : ℝ}, 0 < N → ∀ ω : Circle × ℂ,
      g.Avoids (coord N ω) → ∀ n, g.Fees (planeBox n)
        (Pinned.profile (planeBoxLaw n) (planeBox n)) (coord N ω)
        (C * (1+(g.R + 2000*g.δ)/g.δ)^2) := by
  obtain ⟨e,he,h⟩ := Half.exists_disk_budget ν
  refine ⟨1600*(3*e), by positivity, ?_⟩
  intro g N hN ω ha n
  have heq (A : Set ℂ) : clip (planeBox n) (coord N ω) (A \ g.seam) =
      clip (planeBox n) (coord N ω) A := by
    ext i
    simp only [mem_clip,mem_sdiff,ha i,not_false_eq_true,and_true]
  have aux {A B : Set ℂ} (hs : g.apart A B) := hs.mesh_separated.budget
    he.le (Pinned.law (planeBoxLaw n) (planeBox n))
    (rescale hN (h n ω _ (mul_pos hN (div_pos g.mesh.positive (by norm_num)))))
  intro A B hs
  rcases hs with hs|hs
  · have hb := aux hs
    rw [heq,heq] at hb
    exact hb
  · have hb := aux hs
    rw [heq,heq] at hb
    refine ⟨hb.disjoint.symm,fun Z hZ => ?_⟩
    rw [info_symm]
    exact hb.bound Z hZ

end UniqueCFT.Entropy.Sweep.Curve.Gate
end
