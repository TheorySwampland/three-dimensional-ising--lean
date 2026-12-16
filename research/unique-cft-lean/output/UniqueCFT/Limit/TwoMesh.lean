module

public import UniqueCFT.Analysis.Incommensurable.Cover
public import UniqueCFT.Limit.Equivalence
import UniqueCFT.Limit.Orbit
import IsingI.LawUnique

/-! The two-mesh criterion of Ising II. Weak convergence on two complete
geometric meshes suffices, with no agreement of the two limits assumed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Filter Set
open scoped Topology
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {μ η : FieldLaw} {b d : ℝ}

/-- Weak convergence on the *entire* geometric sequence with base b. -/
def GeometricLimit (ν : CriticalState) (p : NormalizationTest) (b : ℝ) (μ : FieldLaw) : Prop :=
  Tendsto (fun j : ℕ => normalizedFieldLaw ν p ((b ^ j)⁻¹)) atTop (𝓝 μ)

/-- Two individual limits with no equality imposed on their laws. -/
def TwoMeshLimit (ν : CriticalState) (p : NormalizationTest) (b d : ℝ) : Prop :=
  (∃ μ : FieldLaw, GeometricLimit ν p b μ) ∧ (∃ η : FieldLaw, GeometricLimit ν p d η)

/-- A geometric sequence is a legitimate vanishing real mesh. -/
theorem GeometricLimit.subsequential (h : GeometricLimit ν p b μ) (hb : 1 < b) :
    IsSubsequentialScalingLimit ν p (fun j : ℕ => (b ^ j)⁻¹) μ :=
  ⟨⟨fun j => inv_pos.mpr (pow_pos (zero_lt_one.trans hb) j),
    (tendsto_inverse_geometric hb).mono_right nhdsWithin_le_nhds⟩, h⟩

/-- Convergence in the variance unit along every sufficiently small positive
mesh supplies the limit along any prescribed geometric sequence. -/
theorem geometric_limit_of_full (h : IsFullScalingLimit ν p μ) (hb : 1 < b) :
    GeometricLimit ν p b μ :=
  h.comp (tendsto_inverse_geometric hb)

/-- The two powers may be based on any two reals greater than one with an
irrational logarithmic ratio. Transport follows from the Ising field estimates. -/
theorem full_of_incommensurable_meshes (hb : 1 < b) (hd : 1 < d)
    (hirr : Irrational (Real.log b / Real.log d))
    (hμ : GeometricLimit ν p b μ) (hη : GeometricLimit ν p d η) :
    μ = η ∧ IsFullScalingLimit ν p μ := by
  have := IsingI.fieldLaw_t2Space
  refine tendsto_of_two_geometric_meshes (F := normalizedFieldLaw ν p)
    hb hd hirr hμ hη ?_
  intro s hs
  have hp := (inv_pos.mpr (zero_lt_one.trans hb)).trans_le hs.1
  refine ⟨transportLaw p μ s hp, fun n r hn hr ht => ?_⟩
  exact (transport_limit (reindex_limit (hμ.subsequential hb) hn) hr hp ht).2

/-- The dyadic and triadic limits agree, and give the limit at all spacings. -/
theorem full_of_two_meshes
    (h2 : Tendsto (fun j : ℕ => normalizedFieldLaw ν p (((2 : ℝ) ^ j)⁻¹)) atTop (𝓝 μ))
    (h3 : Tendsto (fun j : ℕ => normalizedFieldLaw ν p (((3 : ℝ) ^ j)⁻¹)) atTop (𝓝 η)) :
    μ = η ∧ IsFullScalingLimit ν p μ :=
  full_of_incommensurable_meshes (ν := ν) (p := p) (b := 2) (d := 3)
    (by norm_num) (by norm_num) irrational_log_two_div_log_three h2 h3

/-- For fixed variance units the two complete sequences characterize existence
of a full scaling limit. -/
theorem two_meshes_iff_exists_full (ν : CriticalState) (p : NormalizationTest) :
    TwoMeshLimit ν p 2 3 ↔ ∃ μ : FieldLaw, IsFullScalingLimit ν p μ := by
  constructor
  · rintro ⟨⟨μ, h2⟩, ⟨η, h3⟩⟩
    exact ⟨μ, (full_of_two_meshes (ν := ν) (p := p) (μ := μ) (η := η) h2 h3).2⟩
  · rintro ⟨μ, hμ⟩
    exact ⟨⟨μ, geometric_limit_of_full (ν := ν) hμ (by norm_num)⟩,
      ⟨μ, geometric_limit_of_full (ν := ν) hμ (by norm_num)⟩⟩

/-- The two-sequence hypothesis of Ising II is equivalent to full convergence
in a positive deterministic normalization and uniqueness across all such units. -/
theorem two_meshes_iff_unique_full_limit (ν : CriticalState) (p : NormalizationTest) :
    TwoMeshLimit ν p 2 3 ↔ UniqueFullLimit ν :=
  (two_meshes_iff_exists_full ν p).trans (exists_full_iff_unique_full_limit ν p)

end UniqueCFT
end
