module

public import UniqueCFT.Lattice.Report.Arc.Far.Remainder
public import UniqueCFT.Lattice.Report.Arc.Taper
public import UniqueCFT.Analysis.Rigidity.Profile.RadialHigh

/-! A separated finite-ring readout has arbitrarily rapid decay
after sufficiently many differences on the moving leg. No estimate
on the required difference order is assumed here. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Far

open QFTModel.Ising3D Null Radial Resampling Rigidity.Profile
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius latticeRadius_eq_zero)
open scoped TensorProduct Classical

variable {B H Y : Type} [CommRing B] [Algebra ℝ B]
    [AddCommGroup H] [Module ℝ H] {b : Null.Base B} {w : Weight} {a : Y}
    {L : Local B Y →ₗ[B] Mark B H}

theorem sample_diff (L : Local B Y →ₗ[B] Mark B H)
    (l : Mark B H →ₗ[ℝ] ℝ) (J V : Local B Y) (i : Fin 3) (n : ℕ) :
    diff (List.replicate n i) (sample L l J V) =
      sample L l J (((shiftA B Y (step i) - 1)^n) V) := by
  induction n with
  | zero => rw [List.replicate_zero,pow_zero,one_apply_eq_self,diff]
  | succ n ih =>
    funext z
    rw [List.replicate_succ,diff_cons,ih,pow_succ',mul_apply_eq_comp,LinearMap.sub_apply,
      one_apply_eq_self,sample_sub,sample_shift]

variable [FiniteDimensional ℝ B] [Fintype Y] {q : B ⊗[ℝ] Space Y}

theorem high (hL : let _ := localTopology Y; ScalarRead L)
    (hz : ∀ F ∈ extended b w a q, L F = 0) (hq : RegularEnergy w a q)
    (hs : ∀ d p : ℕ, ∀ i : Site, ∃ N : ℕ, ∀ V : Local B Y,
      FiniteOrder d p (fun k => project b w a q k (((shiftA B Y i - 1)^N) V)))
    (J V : Local B Y) (l : Mark B H →ₗ[ℝ] ℝ) : High (sample L l J V) := by
  obtain ⟨p,C,hc,hb⟩ := read_control hL l
  intro d i
  obtain ⟨N,hN⟩ := hs (d+p+p) p (step i)
  obtain ⟨K,hK,hk⟩ := pair_remainder_fixed hz hq hc hb d J _ (hN V)
  refine ⟨N,K,hK,fun z => ?_⟩
  have h₀ : latticeRadius 0 ≤ latticeRadius z := by
    rw [latticeRadius_eq_zero.mpr rfl]; exact Nat.zero_le _
  have h₁ : latticeRadius z ≤ latticeRadius (0-z) := by
    rw [IsingI.Harnack.radius_symm,sub_zero]
  rw [sample_diff,extent,real_norm,Real.norm_eq_abs]
  simpa only [sample,pairAt,Arc.shift_zero] using hk _ 0 z h₀ le_rfl h₁

end UniqueCFT.Report.Arc.Far
end
