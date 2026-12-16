module

public import UniqueCFT.Conformal.Spectrum.Physical
public import UniqueCFT.Field.Spectrum.Cluster

/-! Vacuum uniqueness. Spatial clustering rules out all non-vacuum
invariants on a single spatial line. The spectral cone estimate sends
every zero-energy state to this invariant subspace. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS.Spectrum

open Diamond.Domain Filter
open QFTInfra.Foundation QFTInfra.WightmanAxiom
open scoped Topology InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem fixed_of_zero_energy (U : OneParameterUnitaryGroup E) {x : E}
    (hx : x ∈ U.generatorDomain) (he : energy U x = 0) (t : ℝ) : U.U t x = x := by
  have hd (s : ℝ) : HasDerivAt (fun s => U.U s x) 0 s := by
    simpa [he] using hasDerivAt_energy_at U hx s
  simpa only [U.zero, one_apply_eq_self] using is_const_of_deriv_eq_zero
    (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0

theorem zero_energy_of_fixed (U : OneParameterUnitaryGroup E) {x : E}
    (hf : ∀ t, U.U t x = x) : x ∈ U.generatorDomain ∧ energy U x = 0 := by
  have hd : HasDerivAt (fun t => U.U t x) 0 0 := by
    simp_rw [hf]
    exact hasDerivAt_const _ _
  exact ⟨mem_generatorDomain_of_hasDerivAt U hd, by rw [energy, hd.deriv, smul_zero]⟩

variable (R : WightmanFamily 2)

def vacuumPart (x : space R) := ⟪vacuum R,x⟫_ℂ • vacuum R

theorem fixed_vacuumPart (x : space R) (a : Point 2) :
    translation R a (vacuumPart R x) = vacuumPart R x := by
  rw [vacuumPart, map_smul, translation_vacuum]

theorem unique_invariant {x : space R}
    (hf : ∀ t : ℝ, translation R (t • Diamond.space 0) x = x) :
    x = vacuumPart R x := by
  apply ext_inner_left ℂ
  intro y
  have hp : ∀ᶠ t : ℝ in atTop, (t • Diamond.space 0) 0 = 0 := by
    exact Eventually.of_forall (by simp [Diamond.space])
  have hu : Tendsto (fun t : ℝ => ∑ j : Fin 2, ((t • Diamond.space 0) j.succ)^2)
      atTop atTop := by
    simp [Fin.sum_univ_two, Diamond.space]
  have h := cluster R (a := fun t : ℝ => t • Diamond.space 0) hp hu y x
  simp only [hf] at h
  rw [vacuumPart, inner_smul_right, mul_comm]
  exact tendsto_nhds_unique tendsto_const_nhds h

theorem unique_ground {x : space R} (hx : x ∈ (timeGroup R Diamond.time).generatorDomain)
    (h0 : energy (timeGroup R Diamond.time) x = 0) : x = vacuumPart R x := by
  obtain ⟨hd,hb⟩ := momentum_control R 0 hx
  have he : energy (timeGroup R (Diamond.space 0)) x = 0 := norm_le_zero_iff.mp
    (by simpa only [h0, norm_zero] using hb)
  exact unique_invariant R (fixed_of_zero_energy _ hd he)

theorem ground_iff (x : space R) :
    (x ∈ (timeGroup R Diamond.time).generatorDomain ∧
       energy (timeGroup R Diamond.time) x = 0) ↔ x = vacuumPart R x := by
  refine ⟨fun h => unique_ground R h.1 h.2, fun h => zero_energy_of_fixed _ (fun t => ?_)⟩
  rw [h, timeGroup_apply, fixed_vacuumPart]

end UniqueCFT.GNS.Spectrum
end
