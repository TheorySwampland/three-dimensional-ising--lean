module

public import StressTensor.Probe.Coarse.Main
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! At each fixed aspect ratio a single integer annulus works for all
centers in the inner window and all the outer tests. The number of
outer layers may depend on the aspect ratio. -/

@[expose] public section
noncomputable section
namespace StressTensor.Probe.Coarse

open Filter QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology

variable {m : ℕ} {f : Fin m → RealTest} {ρ : RealTest} {ω : ℝ}

theorem cover (hω : ω < 1)
    (hi : ∀ y ∈ tsupport ⇑ρ, ‖y‖ < 1/8) (hf : IsCompactFamily f)
    (ho : ∀ i, ∀ v ∈ tsupport ⇑(f i), 1/2 < ‖v‖) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∃ L : ℕ, 0 < boxCutoff ω h ∧ boxCutoff ω h < L ∧
      ∀ y ∈ tsupport ⇑ρ, ∀ i, tsupport ⇑(f i) ⊆
        {v | h * (boxCutoff ω h : ℝ) < ‖v-y‖ ∧ ‖v-y‖ < h * (L : ℝ)} := by
  have hc : IsCompact (⋃ i, tsupport ⇑(f i)) := isCompact_iUnion fun i => (hf i).isCompact
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuousOn continuous_id.continuousOn
  filter_upwards [self_mem_nhdsWithin,
    (boxCutoff_small hω).eventually_lt_const (by norm_num : (0:ℝ)<1/4)] with h hh hs
  have hp : 0 < h := hh
  obtain ⟨L,hL⟩ := exists_nat_gt (max (boxCutoff ω h : ℝ) ((B+1)/h))
  have hML := (le_max_left _ _).trans_lt hL
  have hu := (div_lt_iff₀' hp).mp ((le_max_right _ _).trans_lt hL)
  have hm := (show 0 < h^(-ω) by positivity).trans (boxCutoff_gt ω hp)
  refine ⟨L,by exact_mod_cast hm,by exact_mod_cast hML,?_⟩
  intro y hy i v hv
  have hvB : ‖v‖ ≤ B := hB _ (Set.mem_iUnion.mpr ⟨i,hv⟩)
  constructor
  · linarith only [hs,hi y hy,ho i v hv,norm_le_norm_sub_add v y]
  exact (norm_sub_le v y).trans_lt (by linarith only [hu,hvB,hi y hy])

variable {X : ℝ → ℕ → ℝ → ℝ} {q : ℝ → ℕ}

/-- The auxiliary outer radius is absent from the observed quantity.
It is used only in establishing a limit at a fixed aspect ratio. -/
def boxValue (X : ℝ → ℕ → ℝ → ℝ) (ω : ℝ) (q : ℝ → ℕ) (h : ℝ) : ℝ :=
  limUnder atTop (fun R => X R (width (q h) h R) (boxCutoff ω h))

theorem fixed_of_exists (hω : ω < 1) (hq : ∀ᶠ h in 𝓝[>] (0 : ℝ), Odd (q h))
    (hx : ∀ᶠ h in 𝓝[>] (0 : ℝ), ∃ y : ℝ,
      Tendsto (fun R => X R (width (q h) h R) (boxCutoff ω h)) atTop (𝓝 y)) :
    Fixed X ω (boxValue X ω q) := by
  refine box_multiple hω hq ?_
  filter_upwards [hx] with h he
  obtain ⟨y,hy⟩ := he
  rw [boxValue,hy.limUnder_eq]
  exact hy

theorem fixed_of_cover (hω : ω < 1)
    (hi : ∀ y ∈ tsupport ⇑ρ, ‖y‖ < 1/8) (hf : IsCompactFamily f)
    (ho : ∀ i, ∀ v ∈ tsupport ⇑(f i), 1/2 < ‖v‖)
    (hq : ∀ᶠ h in 𝓝[>] (0 : ℝ), Odd (q h))
    (hx : ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ M L : ℕ, 0 < M → M < L →
      (∀ y ∈ tsupport ⇑ρ, ∀ i, tsupport ⇑(f i) ⊆
        {v | h * (M : ℝ) < ‖v-y‖ ∧ ‖v-y‖ < h * (L : ℝ)}) →
      ∃ y : ℝ, Tendsto (fun R => X R (width (q h) h R) M) atTop (𝓝 y)) :
    Fixed X ω (boxValue X ω q) := by
  refine fixed_of_exists hω hq ?_
  filter_upwards [cover hω hi hf ho,hx] with h hc hx'
  obtain ⟨L,hM,hL,he⟩ := hc
  exact hx' _ L hM hL he

end StressTensor.Probe.Coarse
end
