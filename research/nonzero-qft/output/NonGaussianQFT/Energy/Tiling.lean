module

public import NonGaussianQFT.Energy.Form
public import NonGaussianQFT.Energy.TentRefinement
public import NonGaussianQFT.Energy.TilingSum

/-! Energy comparison for a large discrete tent refined into small translates.
The trace of the interactions of nearby translates gives the main term. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.Lattice

/-- Pairings of congruent cells at the nearby lattice displacements. -/
def nearTrace (ν : CriticalState) (r : ℕ) : ℝ :=
  ∑ z ∈ box 2, cross ν (tent r) (shift (r • z) (tent r))

theorem cross_shift_shift (ν : CriticalState) (i j : Site) (u v : Profile) :
    cross ν (shift i u) (shift j v) = cross ν u (shift (j - i) v) := by
  rw [← cross_shift ν i u (shift (j - i) v), ← shift_add, add_sub_cancel]

namespace HasEnergyBound

variable {ν : CriticalState} (h : HasEnergyBound ν)
include h

/-- The energy controls every pairing with a translate of the same profile. -/
theorem abs_cross_shift_le (u : Profile) (z : Site) :
    |cross ν u (shift z u)| ≤ energy ν u := by
  have hsq := h.cross_sq_le u (shift z u)
  rw [energy_shift, ← pow_two] at hsq
  exact abs_le_of_sq_le_sq hsq (energy_nonneg _ _)

/-- Expand the energy of a finite combination of translates as a sum with
kernel depending only on the difference of the two cell indices. -/
theorem energy_sum_shift (S : Finset Site) (f : Site → ℝ) (r : ℕ) (u : Profile) :
    energy ν (∑ i ∈ S, f i • shift (r • i) u) =
      ∑ i ∈ S, ∑ j ∈ S, f i * f j * cross ν u (shift (r • (j - i)) u) := by
  rw [← h.form_self, map_sum h.form, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [h.form_apply, h.cross_smul_left, h.cross_smul_right, cross_shift_shift, smul_sub, mul_assoc]

/-- Distant cells cost at most the number of ordered cell pairs times the
uniform error. On nearby cells, translation invariance cancels the first
variation of the coarse tent, leaving an error linear in its radius. -/
theorem exists_tent_tiling_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ r m : ℕ, 0 < r → 0 < m → ∀ ε : ℝ, 0 ≤ ε →
      (∀ z ∈ box (2*m), z ∉ box 2 →
        |cross ν (tent r) (shift (r • z) (tent r))| ≤ ε) →
      |energy ν (tent (r*m)) - nearTrace ν r * dot (tent m) (tent m)| ≤
        C * ((m : ℝ) * energy ν (tent r) + (m : ℝ)^6 * ε) := by
  refine ⟨125 * 27 * 36, by norm_num, ?_⟩
  intro r m hr hm ε hε hfar
  rw [tent_mul r m hr hm, h.energy_sum_shift, nearTrace]
  refine abs_sum_pair_sub_trace_le hm (support_tent_subset m) ?_ ?_
    (K := fun z => cross ν (tent r) (shift (r • z) (tent r)))
    (energy_nonneg _ _) hε (fun z _ => h.abs_cross_shift_le _ _) hfar
  · intro x
    rw [abs_of_nonneg (tent_nonneg _ _)]
    exact tent_le_one _ _
  · intro z hz x
    have hz₂ : latticeRadius z ≤ 2 := by
      rw [latticeRadius, Finset.sup_le_iff]
      intro i _
      have := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hz i)
      omega
    refine (abs_tent_sub_le hm x (x - z)).trans ?_
    rw [sub_sub_cancel]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg m)
    exact_mod_cast (show 3 * latticeRadius z ≤ 6 by omega)

end HasEnergyBound
end ConstructiveQFT.Model.Ising3D.ScalingLimit.Lattice
end
