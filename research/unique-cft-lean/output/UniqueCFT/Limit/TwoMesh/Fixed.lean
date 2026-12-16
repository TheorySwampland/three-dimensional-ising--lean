module

public import UniqueCFT.Limit.TwoMesh
public import UniqueCFT.Limit.OrbitDense
import IsingI.LawUnique

/-! On a complete geometric mesh the limit is already fixed by its base.
Consequently one additional incommensurable scale suffices for a full limit. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Filter Set
open scoped Topology
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw} {b d : ℝ}

/-- Shifting the index of a geometric sequence by one gives the base dilation. -/
theorem GeometricLimit.fixed_base (h : GeometricLimit ν p b μ) (hb : 1 < b) :
    transportLaw p μ b (zero_lt_one.trans hb) = μ := by
  have hb0 := zero_lt_one.trans hb
  have ht := reindex_limit (h.subsequential hb) (tendsto_add_atTop_nat 1)
  refine IsingI.law_limit_unique ?_ (h.subsequential hb).2
  refine (transport_const ht hb0).2.congr ?_
  intro j
  simp only [Function.comp_apply, pow_succ, mul_inv_rev, mul_inv_cancel_left₀ hb0.ne']

/-- A fixed tangent reached on a complete geometric mesh controls every real mesh. -/
theorem GeometricLimit.full_of_fixed (h : GeometricLimit ν p b μ) (hb : 1 < b)
    (hμ : IsFixedTangent p μ) : IsFullScalingLimit ν p μ := by
  have hb0 := zero_lt_one.trans hb
  refine tendsto_of_vanishing_mesh fun a ha => ?_
  refine tendsto_of_subseq_tendsto fun k hk => ?_
  obtain ⟨φ, n, s, _, hn, hs, hr⟩ := geometric_mesh_subseq hb (a := a ∘ k)
    (fun j => ha.1 (k j)) (ha.2.comp hk)
  have ht := transport_limit (reindex_limit (h.subsequential hb) hn)
    (r := fun j => a (k (φ j)) * b ^ n j)
    (fun j => mul_pos (ha.1 _) (pow_pos hb0 _)) ((inv_pos.mpr hb0).trans_le hs.1) hr
  rw [hμ] at ht
  refine ⟨φ, ht.2.congr ?_⟩
  intro j
  simp only [Function.comp_apply, mul_inv_cancel_right₀ (pow_pos hb0 _).ne']

/-- One full geometric sequence and one additional exact dilation of its limit
suffice. There is no hypothesis on convergence of the second sequence. -/
theorem GeometricLimit.full_of_extra_scale (h : GeometricLimit ν p b μ)
    (hb : 1 < b) (hd : 1 < d) (hirr : Irrational (Real.log b / Real.log d))
    (hd' : transportLaw p μ d (zero_lt_one.trans hd) = μ) :
    IsFullScalingLimit ν p μ :=
  h.full_of_fixed hb (fixed_of_two_scales (h.subsequential hb) hb hd hirr
    (h.fixed_base hb) hd')

/-- For a dyadic limit only the dilation by three remains to be checked. -/
theorem GeometricLimit.full_of_fixed_three (h : GeometricLimit ν p 2 μ)
    (h3 : transportLaw p μ 3 (by norm_num) = μ) : IsFullScalingLimit ν p μ :=
  h.full_of_extra_scale (by norm_num) (by norm_num) irrational_log_two_div_log_three h3

end UniqueCFT
end
