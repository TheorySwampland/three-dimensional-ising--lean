module

public import UniqueCFT.Lattice.Report.Arc.Far.Bundle
public import UniqueCFT.Lattice.Report.Arc.Far.Replace
import NonzeroQFT.AtlasUpperCubeGeometry
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Remainder estimate for any number of moving exterior insertions.
The position exponent and the seminorm are chosen once. Increasing
the requested order changes only the decay required of the inner
resampling, so the spectral cutoff can be chosen last. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Far

open QFTModel.Ising3D Null Separation
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)
open scoped TensorProduct Classical

variable {ι τ : Type*} {B Y : Type} [CommRing B] [Algebra ℝ B]
    {s : Scale ι} {k : ι → ℕ} {u v : ι → Site} {J K : ι → Local B Y}

variable [FiniteDimensional ℝ B]

theorem total_rows (p : ℕ) (h : s.Rows J) :
    s.Bound (fun i => total p (J i)) :=
  Scale.sum Finset.univ (F := fun j i => gauge p
    (coefficient ((Module.finBasis ℝ B).coord j) (J i))) (fun _ => h _ _)

variable {H : Type} [AddCommGroup H] [Module ℝ H]
    {L : Local B Y →ₗ[B] Mark B H} {l : Mark B H →ₗ[ℝ] ℝ} {C : ℝ} {p : ℕ}

private theorem shifted_read (hc : 0 ≤ C)
    (hb : ∀ F G : Local B Y, |l (L (Arc.prod B Y F G))| ≤ C * total p F * total p G)
    (z : Site) (F V : Local B Y) :
    |l (L (Arc.prod B Y F (shiftA B Y z V)))| ≤
      (C*total p F*(2*(1+(latticeRadius z:ℝ))^p))*total p V := by
  rw [mul_assoc (C*total p F)]
  exact (hb _ _).trans (mul_le_mul_of_nonneg_left (total_shift _ _ _)
    (mul_nonneg hc (total_nonneg _ _)))

private theorem factors (C : ℝ) (h : s.Rows J)
    (hu : Short s (fun i => latticeRadius (u i))) (p : ℕ) :
    s.Bound (fun i => C * total p (J i) * (2*(1+(latticeRadius (u i):ℝ))^p)) :=
  ((total_rows p h).const_mul C).mul ((hu.succ.pow p).const_mul _)

theorem FiniteOrder.at_radius {d : ℕ} {P : ℕ → Local B Y}
    (h : FiniteOrder d p P) (hk : near s k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, s.gap i ^ d * total p (P (k i)) ≤ C := by
  obtain ⟨D,hD,hd⟩ := h.total_bound
  obtain ⟨K,hK,he⟩ := hk
  refine ⟨K^d*D,by positivity,fun i => ?_⟩
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (s.gap_pos i).le (he i) d)
    (total_nonneg _ _)).trans ?_
  rw [mul_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hd _) (pow_nonneg hK _)

variable [Fintype Y] {b : Null.Base B} {w : Radial.Weight} {a : Y}
    {q : B ⊗[ℝ] Radial.Space Y}

theorem Framed.remainder (h : Framed s u k J) (hu : Short s (fun i => latticeRadius (u i)))
    (hk : near s k) (hL : let _ := localTopology Y; ScalarRead L)
    (hz : ∀ F ∈ Resampling.extended b w a q, L F = 0)
    (hq : Resampling.RegularEnergy w a q) (l : Mark B H →ₗ[ℝ] ℝ) :
    ∃ p Q : ℕ, ∀ N : ℕ, ∀ V : Local B Y,
      FiniteOrder N p (fun m => Resampling.project b w a q m V) →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ i, s.gap i ^ N *
        |l (L (Arc.prod B Y (J i) (shiftA B Y (u i) V)))| ≤ C * s.extent i ^ Q := by
  obtain ⟨G,hG,hE,ho⟩ := h
  obtain ⟨p,C,hC,hb⟩ := read_control hL l
  obtain ⟨P,hP⟩ := factors C hE hu p
  obtain ⟨Q,D,hD,hd⟩ := Scale.coarse_iff.mp (factors C hG hu p)
  refine ⟨p,max P Q,fun N V hv => ?_⟩
  obtain ⟨U,hU,h₁⟩ := hP N
  obtain ⟨W,hW,h₂⟩ := hv.at_radius hk
  have hv₀ := total_nonneg p V
  refine ⟨U*total p V+D*W,by positivity,fun i => ?_⟩
  let v := shiftA B Y (u i) V
  let r := Resampling.project b w a q (k i) V
  let j := J i - G i
  have he : l (L (Arc.prod B Y (J i) v)) = l (L (Arc.prod B Y j v)) +
      l (L (Arc.prod B Y (G i) (shiftA B Y (u i) r))) := by
    rw [← replace_outer hq hz (ho i) V,←map_add,←map_add,←LinearMap.add_apply,←map_add,
      sub_add_cancel]
  have he₁ := (h₁ i).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (s.wide i) (le_max_left P Q)) hU)
  have he₂ := (hd i).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (s.wide i) (le_max_right P Q)) hD)
  have hgap := pow_nonneg (s.gap_pos i).le N
  rw [he,add_mul]
  refine (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans
    (add_le_add (shifted_read hC hb _ _ _) (shifted_read hC hb _ _ _))) hgap).trans ?_
  rw [mul_add]
  apply add_le_add
  · rw [← mul_assoc,mul_right_comm U]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left (le_abs_self _) hgap).trans he₁) hv₀
  rw [mul_left_comm,mul_right_comm D]
  exact mul_le_mul ((le_abs_self _).trans he₂) (h₂ i)
    (mul_nonneg hgap (total_nonneg _ _)) (mul_nonneg hD (pow_nonneg (s.extent_pos i).le _))

end UniqueCFT.Report.Arc.Far
end

