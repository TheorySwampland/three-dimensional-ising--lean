module

public import UniqueCFT.Model.Report.AnalyticEnergy
public import UniqueCFT.Selection.ChartSubset

/-! Finding a point of energy control in the physical topology. A
locally non-isolated subset of fixed radial inputs lifts to a subset
with the same property on the compact stronger chart. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Radial.AnalyticChart

open Filter QFTModel.Ising3D Selection Rigidity
open scoped Topology

set_option synthInstance.maxHeartbeats 100000

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {n : ℕ} {w : Weight} {a : P.menu.A}
    {D : Step P n w a} {B : BlockMap P n w a D.slot D.parameter} {q : Space P.menu.A}
    (H : AnalyticChart D B q) (M : Germ H.R H.x)
    {F : M.Base → H.E →L[ℝ] H.E →L[ℝ] ℝ} {A : Set (Space P.menu.A)}

theorem nearby_kernel_relative {G : M.Base → M.Base →L[ℝ] M.Base →L[ℝ] ℝ}
    (hB : Relative G M.drift)
    (hk : ∃ᶠ y in 𝓝 H.x, y ∈ H.K ∩ H.J ⁻¹' A ∧
      Module.finrank ℝ (FixedKernel H.R y) ≤ 2)
    (ha : ∀ᶠ x in 𝓝 q, x ∈ A → x ∈ B.domain ∧ B.step x = x)
    (hne : ∀ᶠ x in 𝓝 q, x ∈ A → ∃ᶠ y in 𝓝 x, y ∈ A ∧ y ≠ x) :
    ∃ᶠ x in 𝓝 q, x ∈ A ∧ EnergyAt B.domain B.step x := by
  let S := H.K ∩ H.J ⁻¹' A
  have ht : Tendsto H.J (𝓝 H.x) (𝓝 q) := by
    simpa only [H.point] using H.J.continuous.tendsto H.x
  have hf : ∀ᶠ x in 𝓝 H.x, x ∈ S → H.R x = x := by
    filter_upwards [H.agree,ht.eventually ha] with x hg hx hs
    obtain ⟨hd,he⟩ := hx hs.2
    exact H.injective ((hg hs.1 hd).2.trans he)
  have hp : ∀ᶠ x in 𝓝 H.x, x ∈ S → ∃ᶠ y in 𝓝 x, y ∈ S ∧ y ≠ x := by
    filter_upwards [ht.eventually hne,ht.eventually (eventually_eventually_nhds.mpr ha)]
      with x hx he hs
    rw [frequently_iff_forall_eventually_exists_and]
    intro Q hQ
    obtain ⟨_,⟨hy,hn⟩,hd,hu⟩ := ((hx hs.2).and_eventually
      (he.and (eventually_embedded H.injective H.compact hQ))).exists
    obtain ⟨z,hz,rfl⟩ := H.cover (hd hy).1
    exact ⟨z,⟨⟨hz,hy⟩,fun h => hn (congrArg H.J h)⟩,hu z hz rfl⟩
  apply ht.frequently
  apply ((M.nearby_contraction H.analytic hk hf hp).and_eventually
    ((H.near M hB).and (ht.eventually ha))).mono
  rintro x ⟨⟨hx,hc⟩,he,ha'⟩
  exact ⟨hx.2,he hx.1 (ha' hx.2).1 (ha' hx.2).2 hc⟩

theorem nearby_rank_two_relative {G : M.Base → M.Base →L[ℝ] M.Base →L[ℝ] ℝ}
    (hB : Relative G M.drift) (hq : q ∈ A)
    (hd : Module.finrank ℝ M.Base ≤ 2)
    (ha : ∀ᶠ x in 𝓝 q, x ∈ A → x ∈ B.domain ∧ B.step x = x)
    (hne : ∀ᶠ x in 𝓝 q, x ∈ A → ∃ᶠ y in 𝓝 x, y ∈ A ∧ y ≠ x) :
    ∃ᶠ x in 𝓝 q, x ∈ A ∧ EnergyAt B.domain B.step x := by
  rw [M.kernel_base H.analytic] at hd
  refine H.nearby_kernel_relative M hB ?_ ha hne
  exact frequently_nhds_iff.mpr fun _ hx _ =>
    ⟨H.x,hx,⟨H.mem,show H.J H.x ∈ A from H.point.symm ▸ hq⟩,hd⟩

theorem nearby_kernel (hB : M.Reciprocal F)
    (hk : ∃ᶠ y in 𝓝 H.x, y ∈ H.K ∩ H.J ⁻¹' A ∧
      Module.finrank ℝ (FixedKernel H.R y) ≤ 2)
    (ha : ∀ᶠ x in 𝓝 q, x ∈ A → x ∈ B.domain ∧ B.step x = x)
    (hne : ∀ᶠ x in 𝓝 q, x ∈ A → ∃ᶠ y in 𝓝 x, y ∈ A ∧ y ≠ x) :
    ∃ᶠ x in 𝓝 q, x ∈ A ∧ EnergyAt B.domain B.step x := by
  exact H.nearby_kernel_relative M (M.relative H.analytic hB) hk ha hne

theorem nearby_rank_two (hB : M.Reciprocal F) (hq : q ∈ A)
    (hd : Module.finrank ℝ M.Base ≤ 2)
    (ha : ∀ᶠ x in 𝓝 q, x ∈ A → x ∈ B.domain ∧ B.step x = x)
    (hne : ∀ᶠ x in 𝓝 q, x ∈ A → ∃ᶠ y in 𝓝 x, y ∈ A ∧ y ≠ x) :
    ∃ᶠ x in 𝓝 q, x ∈ A ∧ EnergyAt B.domain B.step x := by
  exact H.nearby_rank_two_relative M (M.relative H.analytic hB) hq hd ha hne

end UniqueCFT.Report.Radial.AnalyticChart
end
