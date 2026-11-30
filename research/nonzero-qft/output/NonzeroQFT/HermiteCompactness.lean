module

public import NonzeroQFT.Hermite
public import NonzeroQFT.Magnetization
public import NonzeroQFT.SelectionBlockSum

/-! Compactness of the fixed-probe Ising field on reciprocal integer meshes. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open Filter MeasureTheory
open scoped Topology

/-- The mesh of physical spacings corresponding to a sequence of integer radii. -/
def inverseScale (N : ℕ → ℕ) (j : ℕ) : ℝ := (N j : ℝ)⁻¹

theorem isMesh_inverseScale {N : ℕ → ℕ} (hm : StrictMono N) (hp : ∀ j, 0 < N j) :
    IsMesh (inverseScale N) :=
  ⟨fun j => inv_pos.mpr (Nat.cast_pos.mpr (hp j)),
   tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hm.tendsto_atTop)⟩

/-- Along any increasing sequence of positive integer radii, some subsequence of
the fixed-probe laws converges weakly on the strong Schwartz dual. -/
theorem CriticalState.exists_probeTangent_inverseScale (ν : CriticalState) (N : ℕ → ℕ)
    (hN : StrictMono N) (hp : ∀ j, 0 < N j) :
    ∃ (k : ℕ → ℕ) (μ : FieldLaw), StrictMono k ∧
      IsProbeTangent ν selectionProbe (inverseScale N ∘ k) μ := by
  obtain ⟨q, hq, hbound⟩ := ν.exists_probeFieldLaw_secondMoment_seminorm
  have ha := isMesh_inverseScale hN hp
  have hb (j : ℕ) := hbound (N j) (hp j) (isMagnetizationAtMesh (ha.1 j))
  have hr := cutoffRealizationOfHermiteCovariance (probeFieldLaw ν selectionProbe ∘ inverseScale N)
    q hq 1 zero_le_one (fun j f => (hb j f).1)
    (fun j f => by simpa only [one_mul, Function.comp_apply, inverseScale] using (hb j f).2)
  exact hr.some.exists_probeTangent ha

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
