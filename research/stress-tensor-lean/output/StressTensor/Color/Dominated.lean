module

public import StressTensor.Color.Recovery
public import StressTensor.Mollifier.Magnetic

/-! Joint convergence in center and radius gives a single integrable
majorant on the compact support. The magnetic point pairing is then
identified by uniqueness of the limit of the smoothed integral. -/

@[expose] public section
noncomputable section
namespace StressTensor.Color

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.Joint UniqueCFT.Radial
open UniqueCFT.Diamond.Domain.Magnetic.Plane (vector vector_ae)
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ μ₀ : FieldLaw}
    {Δ ρ : ℝ} {z : ℝ → NormalizationFactor} {R : WightmanFamily 2}
    {V : Point 2 → ℝ → Ambient μ} {G : Ambient μ} {f : RealTest}

theorem compact_bound {K : Set (Point 2)} (hk : IsCompact K)
    {F : ℝ → Point 2 → ℝ} {g : Point 2 → ℝ}
    (ht : ∀ x ∈ K, Tendsto (fun q : ℝ × Point 2 => F q.1 q.2)
      (𝓝[>] 0 ×ˢ 𝓝 x) (𝓝 (g x))) :
    ∃ C : ℝ, ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ x ∈ K, |F r x| ≤ C := by
  let L := (atTop : Filter ℝ) ×ˢ 𝓝[>] (0:ℝ)
  have hh : ∀ᶠ q : (ℝ × ℝ) × Point 2 in L ×ˢ 𝓝ˢ K, |F q.1.2 q.2| ≤ q.1.1 := by
    refine hk.mem_prod_nhdsSet_of_forall ?_
    intro x hx
    have hu : Tendsto (fun q : (ℝ × ℝ) × Point 2 => (q.1.2, q.2))
        (L ×ˢ 𝓝 x) (𝓝[>] 0 ×ˢ 𝓝 x) :=
      (tendsto_snd.comp tendsto_fst).prodMk tendsto_snd
    have hv : Tendsto (fun q : (ℝ × ℝ) × Point 2 => q.1.1) (L ×ˢ 𝓝 x) atTop :=
      tendsto_fst.comp tendsto_fst
    filter_upwards [((ht x hx).abs.comp hu).eventually_le_const (lt_add_one _),
      hv.eventually (eventually_ge_atTop (|g x| + 1))] with q h h'
    exact h.trans h'
  obtain ⟨C, hC⟩ := hh.curry.curry.exists
  exact ⟨C, hC.mono fun _ h => h.self_of_nhdsSet⟩

theorem weighted_dominated (hf : HasCompactSupport ⇑f)
    {F : ℝ → Point 2 → ℝ} {g : Point 2 → ℝ}
    (hi : ∀ᶠ r in 𝓝[>] (0:ℝ), Integrable (fun x => f x * F r x))
    (ht : ∀ x ∈ tsupport ⇑f, Tendsto (fun q : ℝ × Point 2 => F q.1 q.2)
      (𝓝[>] 0 ×ˢ 𝓝 x) (𝓝 (g x))) :
    Integrable (fun x => f x * g x) ∧
    Tendsto (fun r => ∫ x, f x * F r x) (𝓝[>] 0) (𝓝 (∫ x, f x * g x)) := by
  obtain ⟨C, hC⟩ := compact_bound hf.isCompact ht
  have hd : Integrable (fun x => |f x| * C) :=
    (f.continuous.integrable_of_hasCompactSupport hf).abs.mul_const C
  have hb : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ x, ‖f x * F r x‖ ≤ |f x| * C := by
    filter_upwards [hC] with r hr x
    rw [Real.norm_eq_abs, abs_mul]
    by_cases hx : f x = 0
    · simp [hx]
    exact mul_le_mul_of_nonneg_left (hr x (subset_tsupport _ hx)) (abs_nonneg _)
  have hl (x) : Tendsto (fun r => f x * F r x) (𝓝[>] 0) (𝓝 (f x * g x)) := by
    by_cases hx : f x = 0
    · simp [hx]
    exact ((ht x (subset_tsupport _ hx)).comp
      (tendsto_id.prodMk tendsto_const_nhds)).const_mul (f x)
  obtain ⟨s, hs, hm⟩ := exists_seq_forall_of_frequently hi.frequently
  have hg : AEStronglyMeasurable (fun x => f x * g x) volume :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hm n).aestronglyMeasurable)
      (.of_forall fun x => (hl x).comp hs)
  refine ⟨hd.mono' hg (.of_forall fun x =>
    le_of_tendsto (hl x).norm (hb.mono fun _ h => h x)), ?_⟩
  exact tendsto_integral_filter_of_dominated_convergence _ (hi.mono fun _ h => h.aestronglyMeasurable)
    (hb.mono fun _ h => .of_forall h) hd (.of_forall hl)

theorem magnetic_integral (hμ : IsSubsequentialScalingLimit ν p a μ)
    (h : IsMagneticCFTLimit ν z μ₀ R Δ) (hl : IsFullScalingLimit ν p μ)
    (hs : IsScaleCovariant μ Δ) (hv : MagneticFamily ν p μ z V) (hρ : 0 < ρ)
    (hf : HasCompactSupport ⇑f) (hG : ∀ x ∈ tsupport ⇑f, G ∈ localSpace μ (exterior x ρ)) :
    Integrable (fun x => f x * ((probeScale μ₀ p)⁻¹ * ⟪G, V x ρ⟫)) ∧
    ⟪G, vector hμ f⟫ = ∫ x, f x * ((probeScale μ₀ p)⁻¹ * ⟪G, V x ρ⟫) := by
  obtain ⟨hi, ht⟩ := Mollifier.magnetic hμ hf G
  obtain ⟨hj, hu⟩ := weighted_dominated hf (F := fun r x => ⟪G, vector hμ (Bump.centered r x)⟫)
    (g := fun x => (probeScale μ₀ p)⁻¹ * ⟪G, V x ρ⟫) hi
    (fun x hx => bump_pair hμ h hl hs hv hρ (hG x hx))
  exact ⟨hj, tendsto_nhds_unique ht hu⟩

end StressTensor.Color
end
