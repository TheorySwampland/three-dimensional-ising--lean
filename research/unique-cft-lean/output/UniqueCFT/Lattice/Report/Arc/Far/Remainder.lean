module

public import UniqueCFT.Lattice.Report.Arc.Far.Replace
public import UniqueCFT.Lattice.Report.Arc.Far.Weighted
public import UniqueCFT.Lattice.Report.Arc.EdgeDensity
import Mathlib.Tactic.Positivity

/-! A sufficiently high finite-order conditional cancellation makes
either leg of a marked pair negligible to any prescribed order. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Far

open QFTModel.Ising3D Null Radial Resampling Separation
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius latticeRadius_eq_zero)
open scoped TensorProduct Classical

variable {B H Y : Type} [CommRing B] [Algebra ℝ B] [FiniteDimensional ℝ B] [Fintype Y]
    [AddCommGroup H] [Module ℝ H] {b : Null.Base B} {w : Weight} {a : Y}
    {q : B ⊗[ℝ] Space Y} {L : Local B Y →ₗ[B] Mark B H}

theorem pair_remainder_fixed
    (hz : ∀ F ∈ extended b w a q, L F = 0) (hq : RegularEnergy w a q)
    {l : Mark B H →ₗ[ℝ] ℝ} {C : ℝ} {p : ℕ} (hc : 0 ≤ C)
    (hb : ∀ F G : Local B Y, |l (L (prod B Y F G))| ≤ C * total p F * total p G)
    (m : ℕ) (J V : Local B Y)
    (hV : FiniteOrder (m+p+p) p (fun k => project b w a q k V)) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (r : ℕ) (x y : Site), latticeRadius x ≤ r →
      latticeRadius y ≤ r → r ≤ latticeRadius (x-y) →
      (1+(r:ℝ))^m * |l (L (prod B Y (shiftA B Y x J) (shiftA B Y y V)))| ≤ D := by
  obtain ⟨A,ha,hat⟩ := (finite_tail a J (m+p+p) p).total_bound
  obtain ⟨D,hd,hdt⟩ := hV.total_bound
  let W := 4*C*3^(m+p+p)
  have hw : 0 ≤ W := by unfold W; positivity
  have hj := total_nonneg p J
  have hv := total_nonneg p V
  refine ⟨W*(A*total p V + total p J * D) + |l (L (prod B Y J V))|,by positivity,?_⟩
  intro r x y hx hy hr
  rcases r.eq_zero_or_pos with h0|h0
  · subst r
    rw [latticeRadius_eq_zero.mp (Nat.eq_zero_of_le_zero hx),
      latticeRadius_eq_zero.mp (Nat.eq_zero_of_le_zero hy),Arc.shift_zero,Arc.shift_zero,
      Nat.cast_zero,add_zero,one_pow,one_mul]
    exact le_add_of_nonneg_left (by positivity)
  apply le_add_of_le_of_nonneg _ (abs_nonneg _)
  let k := r/3
  have hk : k+k < latticeRadius (x-y) := by unfold k; omega
  have hk' : r ≤ 3*k+2 := by unfold k; omega
  have he : l (L (prod B Y (shiftA B Y x J) (shiftA B Y y V))) =
      l (L (prod B Y (shiftA B Y x (J - truncate a k J)) (shiftA B Y y V))) +
      l (L (prod B Y (shiftA B Y x (truncate a k J))
        (shiftA B Y y (project b w a q k V)))) := by
    rw [← replace_truncate hq hz hk J V]
    simp only [map_sub,LinearMap.sub_apply,sub_add_cancel]
  rw [he]
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)).trans ?_
  rw [mul_add,mul_add W]
  apply add_le_add
  · exact (weighted hc hb hx hy hk' m _ _).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hat k) hv) hw)
  · refine (weighted hc hb hx hy hk' m _ _).trans (mul_le_mul_of_nonneg_left ?_ hw)
    rw [mul_comm _ (total p (truncate a k J)),mul_assoc]
    exact mul_le_mul (total_truncate a p k J) (hdt k)
      (mul_nonneg (by positivity) (total_nonneg _ _)) hj

theorem pair_remainder (hL : let _ := localTopology Y; ScalarRead L)
    (hz : ∀ F ∈ extended b w a q, L F = 0) (hq : RegularEnergy w a q)
    (l : Mark B H →ₗ[ℝ] ℝ) (m : ℕ) :
    ∃ d p : ℕ, ∀ J V : Local B Y, FiniteOrder d p (fun k => project b w a q k V) →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (r : ℕ) (x y : Site), latticeRadius x ≤ r →
        latticeRadius y ≤ r → r ≤ latticeRadius (x-y) →
        (1+(r:ℝ))^m * |l (L (prod B Y (shiftA B Y x J) (shiftA B Y y V)))| ≤ C := by
  obtain ⟨p,C,hc,hb⟩ := read_control hL l
  exact ⟨m+p+p,p,pair_remainder_fixed hz hq hc hb m⟩

theorem remainder (hL : let _ := localTopology Y; ScalarRead L)
    (hz : ∀ F ∈ extended b w a q, L F = 0) (hq : RegularEnergy w a q)
    (l : Mark B H →ₗ[ℝ] ℝ) (m : ℕ) :
    ∃ d p : ℕ, ∀ J V : Local B Y, FiniteOrder d p (fun k => project b w a q k V) →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ u : Site, (1+(latticeRadius u:ℝ))^m * |sample L l J V u| ≤ C := by
  obtain ⟨d,p,hp⟩ := pair_remainder hL hz hq l m
  refine ⟨d,p,fun J V h => ?_⟩
  obtain ⟨C,hC,he⟩ := hp J V h
  refine ⟨C,hC,fun u => ?_⟩
  have h₀ : latticeRadius 0 ≤ latticeRadius u := by rw [latticeRadius_eq_zero.mpr rfl]; exact Nat.zero_le _
  have h₁ : latticeRadius u ≤ latticeRadius (0-u) := by rw [IsingI.Harnack.radius_symm,sub_zero]
  simpa only [sample,pairAt,Arc.shift_zero] using he _ 0 u h₀ le_rfl h₁

theorem remainder_left (hL : let _ := localTopology Y; ScalarRead L)
    (hz : ∀ F ∈ extended b w a q, L F = 0) (hq : RegularEnergy w a q)
    (l : Mark B H →ₗ[ℝ] ℝ) (m : ℕ) :
    ∃ d p : ℕ, ∀ J V : Local B Y, FiniteOrder d p (fun k => project b w a q k V) →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ u : Site, (1+(latticeRadius u:ℝ))^m * |sample L l V J u| ≤ C := by
  obtain ⟨d,p,hp⟩ := pair_remainder hL hz hq l m
  refine ⟨d,p,fun J V h => ?_⟩
  obtain ⟨C,hC,he⟩ := hp J V h
  refine ⟨C,hC,fun u => ?_⟩
  have h₀ : latticeRadius 0 ≤ latticeRadius u := by rw [latticeRadius_eq_zero.mpr rfl]; exact Nat.zero_le _
  have h₁ : latticeRadius u ≤ latticeRadius (u-0) := by rw [sub_zero]
  rw [sample,pairAt,prod_comm]
  simpa only [Arc.shift_zero] using he _ u 0 le_rfl h₀ h₁

end UniqueCFT.Report.Arc.Far
end
