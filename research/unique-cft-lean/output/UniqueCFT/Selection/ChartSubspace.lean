module

public import UniqueCFT.Selection.ChartRegular
public import UniqueCFT.Selection.ChartTransfer
public import UniqueCFT.Analysis.Rigidity.Newton.Rank

/-! Energy on a closed invariant space can control the whole finite
trajectory. Only actual inputs lying in the chosen domain are used. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity

open Filter Set Selection
open scoped Topology Classical

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem ContractsOnZeros.rank_three [FiniteDimensional ℝ E] {f : E → E}
    (hd : Module.finrank ℝ E ≤ 3) : ContractsOnZeros f :=
  fun _ h₀ hf hz hne => AnalyticSupport.rank_three ⟨0,h₀⟩ hf hz hd hne

namespace Germ

variable [CompleteSpace E] {x : E} {T : E → E} (M : Germ T x)
    {U : F → F} {K : Set E} {D A : Set F} {J : E →L[ℝ] F}

def Control (_M : Germ T x) : Prop :=
  ∀ A : Set E, x ∈ A → (∀ᶠ y in 𝓝 x, y ∈ A → T y = y) →
    (∀ᶠ y in 𝓝 x, y ∈ A → ∃ᶠ z in 𝓝 y, z ∈ A ∧ z ≠ y) →
    ∀ D : Set E, ∃ᶠ y in 𝓝 x, y ∈ A ∧ EnergyAt D T y

theorem contraction_control
    {B : M.Base → M.Base →L[ℝ] M.Base →L[ℝ] ℝ} (hb : Relative B M.drift)
    (h : ContractsOnZeros M.drift) (ht : AnalyticAt ℝ T x)
    : M.Control := by
  intro S hx hf hp D'
  have hg := M.near_contraction (D := D') (U := T) hb (.of_forall fun _ _ => rfl)
  apply ((M.regular_nearby ht h hx hf hp).and_eventually (hf.and hg)).mono
  exact fun _ ⟨⟨hy,hc⟩,hf',hg'⟩ => ⟨hy,hg' (hf' hy) hc⟩

omit [CompleteSpace E] in
theorem energy_in_subspace (h : M.Control)
    (hJ : Function.Injective J) (hk : IsCompact K) (h₀ : x ∈ K)
    (hd : D ⊆ J '' K)
    (he : ∀ᶠ y in 𝓝 x, y ∈ K → J y ∈ D → T y ∈ K ∧ J (T y) = U (J y))
    (hx : J x ∈ A) (ha : ∀ y ∈ A, y ∈ D ∧ U y = y)
    (hn : ∀ y ∈ A, ∃ᶠ z in 𝓝 y, z ∈ A ∧ z ≠ y) :
    ∃ᶠ z in 𝓝 (J x), z ∈ A ∧ EnergyAt D U z := by
  let S := K ∩ J ⁻¹' A
  have hf : ∀ᶠ y in 𝓝 x, y ∈ S → T y = y := by
    filter_upwards [he] with y hy hs
    obtain ⟨hy',hfix⟩ := ha _ hs.2
    exact hJ ((hy hs.1 hy').2.trans hfix)
  have hp : ∀ᶠ y in 𝓝 x, y ∈ S → ∃ᶠ z in 𝓝 y, z ∈ S ∧ z ≠ y := by
    refine .of_forall fun y hy => ?_
    rw [frequently_iff_forall_eventually_exists_and]
    intro Q hQ
    obtain ⟨_,⟨hz,hz'⟩,hu⟩ := ((hn _ hy.2).and_eventually (eventually_embedded hJ hk hQ)).exists
    obtain ⟨z,hk',rfl⟩ := hd (ha _ hz).1
    exact ⟨z,⟨⟨hk',hz⟩,fun h' => hz' (congrArg J h')⟩,hu z hk' rfl⟩

  apply (J.continuous.tendsto x).frequently
  apply ((h S ⟨h₀,hx⟩ hf hp (K ∩ J ⁻¹' D)).and_eventually
    (eventually_eventually_nhds.mpr he)).mono
  rintro y ⟨⟨hy,hc⟩,he'⟩
  exact ⟨hy.2,hc.embedded hJ hk hd he'⟩

end Germ
end UniqueCFT.Rigidity
end
